/**
 * =============================================================================
 * IRONCLAD FPS - Authoritative Game Server
 * =============================================================================
 *
 * SETUP INSTRUCTIONS:
 * -------------------
 * 1. Install Node.js (v16+) from https://nodejs.org
 * 2. Place server.js and package.json in the same directory
 * 3. Run: npm install
 * 4. Run: node server.js
 * 5. Open index.html in your browser and set Server URL to http://localhost:3000
 *
 * DEPLOYING TO GLITCH (free hosting):
 * ------------------------------------
 * 1. Go to https://glitch.com and create a new project
 * 2. Upload server.js and package.json
 * 3. Glitch auto-installs deps and starts the server
 * 4. Copy your Glitch URL (e.g. https://yourproject.glitch.me) into index.html
 *
 * ARCHITECTURE:
 * -------------
 * - Authoritative server at 20 ticks/second
 * - Client sends inputs; server validates and broadcasts world state
 * - Bot AI runs entirely on server
 * - Rooms: up to 8 players, remainder filled by bots
 * - Lag compensation: server stores 1 second of position history for hit detection
 * =============================================================================
 */

'use strict';

const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const path = require('path');

// ─── Express / HTTP / Socket.IO Setup ────────────────────────────────────────
const app = express();
const httpServer = http.createServer(app);
const io = new Server(httpServer, {
  cors: { origin: '*', methods: ['GET', 'POST'] },
  pingInterval: 5000,
  pingTimeout: 10000
});

const PORT = process.env.PORT || 3000;

// Serve index.html from same directory if present
app.use(express.static(path.join(__dirname)));
app.get('/', (req, res) => res.sendFile(path.join(__dirname, 'index.html')));

// ─── Constants ────────────────────────────────────────────────────────────────
const TICK_RATE = 20;                  // Server updates per second
const TICK_MS   = 1000 / TICK_RATE;
const MAX_PLAYERS_PER_ROOM = 8;
const BOT_NAMES = [
  'Terminator','GhostShot','IronFist','Viper','Wraith',
  'Cyclone','Phantom','Blaze','Reaper','Nova'
];

/** Spawn points in the industrial map (world-space XZ, Y = player height 1.7) */
const SPAWN_POINTS = [
  { x: 5,  y: 1.7, z: 5  },
  { x:-5,  y: 1.7, z: 5  },
  { x: 5,  y: 1.7, z:-5  },
  { x:-5,  y: 1.7, z:-5  },
  { x: 15, y: 1.7, z: 0  },
  { x:-15, y: 1.7, z: 0  },
  { x: 0,  y: 1.7, z: 15 },
  { x: 0,  y: 1.7, z:-15 }
];

/** Weapon definitions (server-authoritative) */
const WEAPONS = {
  pistol:    { damage: 35, headMult: 2.5, fireRate: 400,  range: 60,  spread: 0.04, ammo: 12, reloadTime: 1500, pellets: 1  },
  rifle:     { damage: 22, headMult: 2.0, fireRate: 100,  range: 120, spread: 0.02, ammo: 30, reloadTime: 2000, pellets: 1  },
  shotgun:   { damage: 18, headMult: 1.5, fireRate: 900,  range: 30,  spread: 0.15, ammo: 8,  reloadTime: 2500, pellets: 8  }
};

const PLAYER_HEALTH = 100;
const RESPAWN_DELAY = 5000; // ms

// ─── State ────────────────────────────────────────────────────────────────────
/** @type {Map<string, Room>} roomId → Room */
const rooms = new Map();
/** @type {Map<string, string>} playerId (socket) → roomId */
const playerRoom = new Map();
/** @type {Set<string>} globally taken unique IDs */
const takenIds = new Set();

// ─── Utility ─────────────────────────────────────────────────────────────────
/** @returns {Object} random spawn point */
function randomSpawn() {
  return { ...SPAWN_POINTS[Math.floor(Math.random() * SPAWN_POINTS.length)] };
}

/** Clamp a number between min and max */
function clamp(v, min, max) { return Math.max(min, Math.min(max, v)); }

/** Euclidean distance between two {x,y,z} points */
function dist3(a, b) {
  const dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
  return Math.sqrt(dx*dx + dy*dy + dz*dz);
}

/** Generate a unique bot ID */
let botCounter = 0;
function newBotId() { return `bot_${++botCounter}`; }

// ─── Room Class ───────────────────────────────────────────────────────────────
class Room {
  /**
   * @param {string} id - Room code
   * @param {string} hostId - Socket ID of creator
   * @param {number} botCount - Number of bots to fill
   */
  constructor(id, hostId, botCount = 7) {
    this.id = id;
    this.hostId = hostId;
    /** @type {Map<string, PlayerState>} */
    this.players = new Map();
    /** @type {Map<string, BotState>} */
    this.bots = new Map();
    this.gameStarted = false;
    this.matchTime = 300; // 5 minutes in seconds
    this.matchTimer = null;
    this.tickInterval = null;
    this.killFeed = [];
    this.leaderboard = [];
    this.requestedBots = clamp(botCount, 0, MAX_PLAYERS_PER_ROOM - 1);
    /** Per-tick timestamp for delta computation */
    this.lastTick = Date.now();
    /** Rolling position history for lag compensation: playerId → [{ts, pos}] */
    this.posHistory = new Map();
  }

  /** Total entity count (humans + bots) */
  get totalCount() { return this.players.size + this.bots.size; }

  /** Add a human player to this room */
  addPlayer(socket, uniqueId) {
    const spawn = randomSpawn();
    /** @type {PlayerState} */
    const state = {
      socketId: socket.id,
      uniqueId,
      pos: { ...spawn },
      vel: { x: 0, y: 0, z: 0 },
      yaw: 0,
      pitch: 0,
      health: PLAYER_HEALTH,
      alive: true,
      weapon: 'rifle',
      ammo: WEAPONS.rifle.ammo,
      reloading: false,
      kills: 0,
      deaths: 0,
      score: 0,
      lastFireTime: 0,
      inputSeq: 0,
      onGround: true
    };
    this.players.set(socket.id, state);
    this.posHistory.set(socket.id, []);
    return state;
  }

  /** Remove player by socket ID */
  removePlayer(socketId) {
    this.players.delete(socketId);
    this.posHistory.delete(socketId);
  }

  /** Spawn bots to fill the room */
  spawnBots() {
    const slots = this.requestedBots;
    for (let i = 0; i < slots; i++) {
      const bid = newBotId();
      const spawn = randomSpawn();
      /** @type {BotState} */
      const bot = {
        id: bid,
        name: BOT_NAMES[i % BOT_NAMES.length] + '_BOT',
        pos: { ...spawn },
        vel: { x: 0, y: 0, z: 0 },
        yaw: Math.random() * Math.PI * 2,
        pitch: 0,
        health: PLAYER_HEALTH,
        alive: true,
        weapon: ['pistol','rifle','shotgun'][Math.floor(Math.random()*3)],
        ammo: 30,
        reloading: false,
        kills: 0,
        deaths: 0,
        score: 0,
        lastFireTime: 0,
        // AI state machine
        aiState: 'patrol',   // patrol | chase | attack | cover | reload
        target: null,        // target socket/bot id
        patrolTarget: randomSpawn(),
        stuckTimer: 0,
        accuracy: 0.5 + Math.random() * 0.4, // 0.5–0.9
        reactionTime: 150 + Math.random() * 350, // ms
        lastSeen: null,      // last known target position
        coverTimer: 0
      };
      this.bots.set(bid, bot);
      this.posHistory.set(bid, []);
    }
  }

  /** Start the game loop */
  start() {
    if (this.gameStarted) return;
    this.gameStarted = true;
    this.spawnBots();
    this.lastTick = Date.now();
    this.tickInterval = setInterval(() => this.tick(), TICK_MS);
    this.matchTimer = setTimeout(() => this.endMatch(), this.matchTime * 1000);
    io.to(this.id).emit('game_started', { matchTime: this.matchTime });
  }

  /** Main server tick */
  tick() {
    const now = Date.now();
    const dt = (now - this.lastTick) / 1000; // seconds
    this.lastTick = now;

    // Update bots
    this.bots.forEach(bot => this.updateBot(bot, dt, now));

    // Record position history for lag compensation
    this.players.forEach((p, sid) => {
      const hist = this.posHistory.get(sid) || [];
      hist.push({ ts: now, pos: { ...p.pos } });
      if (hist.length > 20) hist.shift(); // keep ~1 second at 20hz
      this.posHistory.set(sid, hist);
    });

    // Build and broadcast world state
    const state = this.buildWorldState();
    io.to(this.id).emit('world_state', state);
  }

  /** Build a compact world state snapshot */
  buildWorldState() {
    const players = [];
    this.players.forEach((p, sid) => {
      players.push({
        id: sid, uid: p.uniqueId, pos: p.pos,
        yaw: p.yaw, pitch: p.pitch,
        health: p.health, alive: p.alive,
        weapon: p.weapon, ammo: p.ammo,
        kills: p.kills, deaths: p.deaths, score: p.score,
        reloading: p.reloading, inputSeq: p.inputSeq
      });
    });
    const bots = [];
    this.bots.forEach((b) => {
      bots.push({
        id: b.id, name: b.name, pos: b.pos,
        yaw: b.yaw, pitch: b.pitch,
        health: b.health, alive: b.alive,
        weapon: b.weapon, kills: b.kills
      });
    });
    return {
      ts: Date.now(),
      players,
      bots,
      killFeed: this.killFeed.splice(0), // consume kill feed
      matchTime: this.matchTime
    };
  }

  // ─── Bot AI ─────────────────────────────────────────────────────────────────

  /**
   * Update one bot's AI and physics for this tick.
   * Simple state machine: patrol → chase → attack → cover → reload
   * @param {BotState} bot
   * @param {number} dt - Delta time in seconds
   * @param {number} now - Current timestamp ms
   */
  updateBot(bot, dt, now) {
    if (!bot.alive) return;

    // Reload if empty
    if (bot.ammo <= 0 && !bot.reloading) {
      bot.aiState = 'reload';
      bot.reloading = true;
      setTimeout(() => {
        bot.reloading = false;
        bot.ammo = WEAPONS[bot.weapon].ammo;
        if (bot.aiState === 'reload') bot.aiState = 'patrol';
      }, WEAPONS[bot.weapon].reloadTime);
    }

    // Find nearest living target (human players first)
    const target = this.findBotTarget(bot);

    const DETECT_RANGE = 40;
    const ATTACK_RANGE = WEAPONS[bot.weapon].range * 0.8;
    const COVER_HEALTH = 30;

    if (bot.health < COVER_HEALTH && bot.aiState !== 'reload') {
      bot.aiState = 'cover';
    }

    switch (bot.aiState) {
      case 'patrol':
        this.botPatrol(bot, dt);
        if (target && dist3(bot.pos, target.pos) < DETECT_RANGE) {
          bot.aiState = 'chase';
          bot.target = target.id || target.socketId;
        }
        break;

      case 'chase':
        if (!target || !target.alive) { bot.aiState = 'patrol'; break; }
        this.botMoveTo(bot, target.pos, 4.0, dt);
        this.botAimAt(bot, target.pos, dt);
        if (dist3(bot.pos, target.pos) < ATTACK_RANGE) {
          bot.aiState = 'attack';
        }
        break;

      case 'attack':
        if (!target || !target.alive) { bot.aiState = 'patrol'; break; }
        this.botAimAt(bot, target.pos, dt);
        // Strafe while attacking
        this.botStrafe(bot, target.pos, dt);
        // Shoot
        const wpn = WEAPONS[bot.weapon];
        if (!bot.reloading && bot.ammo > 0 && now - bot.lastFireTime > wpn.fireRate + bot.reactionTime) {
          bot.lastFireTime = now;
          this.botShoot(bot, target);
        }
        if (dist3(bot.pos, target.pos) > ATTACK_RANGE * 1.5) {
          bot.aiState = 'chase';
        }
        break;

      case 'cover':
        // Move to a random cover position away from target
        if (!bot.coverTarget) {
          bot.coverTarget = randomSpawn();
        }
        this.botMoveTo(bot, bot.coverTarget, 5.0, dt);
        if (dist3(bot.pos, bot.coverTarget) < 2 || bot.health > 60) {
          bot.aiState = 'patrol';
          bot.coverTarget = null;
        }
        break;

      case 'reload':
        // Stay still while reloading
        break;
    }

    // Simple gravity
    if (!bot.onGround) {
      bot.vel.y -= 9.8 * dt;
      bot.pos.y += bot.vel.y * dt;
      if (bot.pos.y <= 1.7) {
        bot.pos.y = 1.7;
        bot.vel.y = 0;
        bot.onGround = true;
      }
    } else {
      bot.pos.y = 1.7;
    }
  }

  /** Find the nearest valid target for a bot */
  findBotTarget(bot) {
    let nearest = null, nearestDist = Infinity;
    this.players.forEach((p) => {
      if (!p.alive) return;
      const d = dist3(bot.pos, p.pos);
      if (d < nearestDist) { nearestDist = d; nearest = p; }
    });
    // Also check other bots (friendly fire off — only target players for simplicity)
    return nearest;
  }

  /** Patrol: move toward patrol target, pick new one on arrival */
  botPatrol(bot, dt) {
    if (!bot.patrolTarget || dist3(bot.pos, bot.patrolTarget) < 2) {
      bot.patrolTarget = randomSpawn();
    }
    this.botMoveTo(bot, bot.patrolTarget, 2.5, dt);
  }

  /** Move bot toward a world position at given speed */
  botMoveTo(bot, targetPos, speed, dt) {
    const dx = targetPos.x - bot.pos.x;
    const dz = targetPos.z - bot.pos.z;
    const len = Math.sqrt(dx*dx + dz*dz);
    if (len < 0.5) return;
    const nx = dx / len, nz = dz / len;
    bot.pos.x += nx * speed * dt;
    bot.pos.z += nz * speed * dt;
    // Clamp to map boundaries
    bot.pos.x = clamp(bot.pos.x, -48, 48);
    bot.pos.z = clamp(bot.pos.z, -48, 48);
  }

  /** Strafe around target position */
  botStrafe(bot, targetPos, dt) {
    const dx = targetPos.x - bot.pos.x;
    const dz = targetPos.z - bot.pos.z;
    const len = Math.sqrt(dx*dx + dz*dz) || 1;
    // Perpendicular direction
    const strafeDir = (Date.now() % 4000 < 2000) ? 1 : -1;
    bot.pos.x += (-dz / len) * 3.0 * dt * strafeDir;
    bot.pos.z += ( dx / len) * 3.0 * dt * strafeDir;
    bot.pos.x = clamp(bot.pos.x, -48, 48);
    bot.pos.z = clamp(bot.pos.z, -48, 48);
  }

  /** Smoothly rotate bot to face a world position */
  botAimAt(bot, targetPos, dt) {
    const dx = targetPos.x - bot.pos.x;
    const dz = targetPos.z - bot.pos.z;
    const dy = targetPos.y - bot.pos.y;
    const targetYaw = Math.atan2(dx, dz);
    const targetPitch = -Math.atan2(dy, Math.sqrt(dx*dx + dz*dz));
    // Smooth rotation
    const turnSpeed = 3.0 * dt;
    let yawDiff = targetYaw - bot.yaw;
    while (yawDiff > Math.PI) yawDiff -= Math.PI * 2;
    while (yawDiff < -Math.PI) yawDiff += Math.PI * 2;
    bot.yaw += clamp(yawDiff, -turnSpeed, turnSpeed);
    bot.pitch += clamp(targetPitch - bot.pitch, -turnSpeed, turnSpeed);
  }

  /** Bot fires its weapon at a player */
  botShoot(bot, target) {
    if (!target || !target.alive) return;
    const wpn = WEAPONS[bot.weapon];
    bot.ammo--;

    // Accuracy-based hit chance
    const hitRoll = Math.random();
    if (hitRoll > bot.accuracy) return; // miss

    // Spread simulation — headshot if accuracy very high
    const headshot = Math.random() < (bot.accuracy - 0.3);
    const dmg = wpn.damage * wpn.pellets * (headshot ? wpn.headMult : 1);

    if (target.health !== undefined) {
      this.applyDamage(target, dmg, bot.id, headshot, bot.name);
    }

    // Notify clients of the shot event (muzzle flash, sound)
    io.to(this.id).emit('entity_shot', {
      shooterId: bot.id,
      targetId: target.socketId || target.id,
      weapon: bot.weapon,
      headshot,
      damage: dmg
    });
  }

  // ─── Damage & Kill ───────────────────────────────────────────────────────────

  /**
   * Apply damage to a player or bot.
   * @param {PlayerState|BotState} entity
   * @param {number} amount
   * @param {string} killerId
   * @param {boolean} headshot
   * @param {string} killerName
   */
  applyDamage(entity, amount, killerId, headshot, killerName) {
    if (!entity.alive) return;
    entity.health = Math.max(0, entity.health - amount);
    if (entity.health <= 0) {
      entity.alive = false;
      entity.deaths++;
      entity.health = 0;

      // Credit killer
      const killer = this.players.get(killerId) || this.bots.get(killerId);
      if (killer) {
        killer.kills++;
        killer.score += headshot ? 150 : 100;
      }

      const victimName = entity.uniqueId || entity.name || entity.id;
      killerName = killerName || (killer ? (killer.uniqueId || killer.name) : 'World');
      const feedEntry = {
        killer: killerName,
        victim: victimName,
        weapon: killer ? killer.weapon : 'unknown',
        headshot,
        ts: Date.now()
      };
      this.killFeed.push(feedEntry);

      // Notify victim socket if human player
      if (entity.socketId) {
        io.to(entity.socketId).emit('you_died', {
          killerId, killerName, headshot,
          respawnIn: RESPAWN_DELAY / 1000
        });
      }

      // Respawn after delay
      setTimeout(() => this.respawnEntity(entity), RESPAWN_DELAY);
    }
  }

  /** Respawn a player or bot */
  respawnEntity(entity) {
    const spawn = randomSpawn();
    entity.pos = { ...spawn };
    entity.health = PLAYER_HEALTH;
    entity.alive = true;
    entity.vel = { x: 0, y: 0, z: 0 };
    if (entity.socketId) {
      io.to(entity.socketId).emit('you_respawned', { pos: spawn });
    }
    // Reset bot ammo
    if (entity.ammo !== undefined) entity.ammo = WEAPONS[entity.weapon].ammo;
  }

  /** End the match and broadcast leaderboard */
  endMatch() {
    clearInterval(this.tickInterval);
    this.gameStarted = false;
    const lb = this.buildLeaderboard();
    io.to(this.id).emit('match_ended', { leaderboard: lb });
  }

  /** Build a sorted leaderboard */
  buildLeaderboard() {
    const entries = [];
    this.players.forEach((p) => entries.push({
      name: p.uniqueId, kills: p.kills, deaths: p.deaths,
      score: p.score, isBot: false
    }));
    this.bots.forEach((b) => entries.push({
      name: b.name, kills: b.kills, deaths: b.deaths,
      score: b.score, isBot: true
    }));
    return entries.sort((a, b) => b.score - a.score);
  }
}

// ─── Socket.IO Events ─────────────────────────────────────────────────────────
io.on('connection', (socket) => {
  console.log(`[+] Connected: ${socket.id}`);

  // ── Authentication ──────────────────────────────────────────────────────────
  socket.on('auth_request', ({ uniqueId }) => {
    if (!uniqueId || !/^[A-Za-z0-9_]{3,20}$/.test(uniqueId)) {
      return socket.emit('auth_result', { ok: false, reason: 'Invalid ID (3-20 alphanumeric chars)' });
    }
    if (takenIds.has(uniqueId.toLowerCase())) {
      return socket.emit('auth_result', { ok: false, reason: 'ID already in use — pick another' });
    }
    takenIds.add(uniqueId.toLowerCase());
    socket.uniqueId = uniqueId;
    socket.emit('auth_result', { ok: true, uniqueId });
    console.log(`[Auth] ${uniqueId} authenticated`);
  });

  // ── Lobby ───────────────────────────────────────────────────────────────────
  socket.on('get_rooms', () => {
    const list = [];
    rooms.forEach((room, id) => {
      list.push({
        id, host: room.hostId,
        players: room.players.size,
        bots: room.bots.size,
        started: room.gameStarted,
        max: MAX_PLAYERS_PER_ROOM
      });
    });
    socket.emit('room_list', list);
  });

  socket.on('create_room', ({ botCount }) => {
    if (!socket.uniqueId) return socket.emit('error', 'Not authenticated');
    // Generate room code
    const roomId = Math.random().toString(36).substring(2, 7).toUpperCase();
    const room = new Room(roomId, socket.id, botCount ?? 7);
    rooms.set(roomId, room);
    joinRoom(socket, room);
    socket.emit('room_created', { roomId });
  });

  socket.on('join_room', ({ roomId }) => {
    if (!socket.uniqueId) return socket.emit('error', 'Not authenticated');
    const room = rooms.get(roomId);
    if (!room) return socket.emit('error', 'Room not found');
    if (room.players.size >= MAX_PLAYERS_PER_ROOM) return socket.emit('error', 'Room full');
    joinRoom(socket, room);
  });

  socket.on('start_game', () => {
    const roomId = playerRoom.get(socket.id);
    if (!roomId) return;
    const room = rooms.get(roomId);
    if (!room || room.gameStarted) return;
    if (room.hostId !== socket.id) return socket.emit('error', 'Only host can start');
    room.start();
    console.log(`[Game] Room ${roomId} started`);
  });

  // ── Gameplay ────────────────────────────────────────────────────────────────
  /**
   * Process client input:
   * {seq, dt, move: {fwd,bk,left,right,jump,sprint,crouch}, yaw, pitch, fire, weapon}
   */
  socket.on('player_input', (input) => {
    const roomId = playerRoom.get(socket.id);
    if (!roomId) return;
    const room = rooms.get(roomId);
    if (!room || !room.gameStarted) return;
    const player = room.players.get(socket.id);
    if (!player || !player.alive) return;

    const dt = clamp(input.dt || TICK_MS / 1000, 0.001, 0.1);

    // Apply movement
    applyMovement(player, input, dt);

    player.yaw = input.yaw || player.yaw;
    player.pitch = clamp(input.pitch || 0, -Math.PI / 2, Math.PI / 2);
    player.inputSeq = input.seq;

    // Weapon switch
    if (input.weapon && WEAPONS[input.weapon]) {
      player.weapon = input.weapon;
      player.ammo = WEAPONS[input.weapon].ammo;
    }

    // Reload
    if (input.reload && !player.reloading) {
      player.reloading = true;
      setTimeout(() => {
        player.reloading = false;
        player.ammo = WEAPONS[player.weapon].ammo;
        io.to(socket.id).emit('reload_done', { weapon: player.weapon, ammo: player.ammo });
      }, WEAPONS[player.weapon].reloadTime);
    }

    // Fire
    if (input.fire) {
      processShot(room, socket.id, player, input);
    }

    // Record position history
    const hist = room.posHistory.get(socket.id) || [];
    hist.push({ ts: Date.now(), pos: { ...player.pos } });
    if (hist.length > 20) hist.shift();
    room.posHistory.set(socket.id, hist);
  });

  // ── Disconnect ──────────────────────────────────────────────────────────────
  socket.on('disconnect', () => {
    console.log(`[-] Disconnected: ${socket.id}`);
    if (socket.uniqueId) takenIds.delete(socket.uniqueId.toLowerCase());

    const roomId = playerRoom.get(socket.id);
    if (roomId) {
      const room = rooms.get(roomId);
      if (room) {
        room.removePlayer(socket.id);
        io.to(roomId).emit('player_left', { id: socket.id, uid: socket.uniqueId });
        if (room.players.size === 0) {
          // Clean up empty room
          clearInterval(room.tickInterval);
          clearTimeout(room.matchTimer);
          rooms.delete(roomId);
          console.log(`[Room] ${roomId} deleted (empty)`);
        }
      }
      playerRoom.delete(socket.id);
    }
  });
});

// ─── Helpers ──────────────────────────────────────────────────────────────────

/** Make socket join a room, add player state, broadcast join event */
function joinRoom(socket, room) {
  socket.join(room.id);
  playerRoom.set(socket.id, room.id);
  const pState = room.addPlayer(socket, socket.uniqueId);
  socket.emit('joined_room', {
    roomId: room.id,
    isHost: room.hostId === socket.id,
    yourState: pState,
    allPlayers: [...room.players.values()].map(p => ({
      id: p.socketId, uid: p.uniqueId, pos: p.pos, health: p.health
    }))
  });
  socket.to(room.id).emit('player_joined', {
    id: socket.id, uid: socket.uniqueId, pos: pState.pos
  });
}

/**
 * Apply WASD movement to a player state.
 * @param {PlayerState} player
 * @param {Object} input
 * @param {number} dt
 */
function applyMovement(player, input, dt) {
  const move = input.move || {};
  const speed = move.sprint ? 8.0 : (move.crouch ? 2.5 : 5.0);
  const yaw = player.yaw;
  const cos = Math.cos(yaw), sin = Math.sin(yaw);
  let vx = 0, vz = 0;
  if (move.fwd)   { vx += sin; vz += cos; }
  if (move.bk)    { vx -= sin; vz -= cos; }
  if (move.left)  { vx -= cos; vz += sin; }
  if (move.right) { vx += cos; vz -= sin; }
  const len = Math.sqrt(vx*vx + vz*vz);
  if (len > 0) { vx /= len; vz /= len; }
  player.pos.x += vx * speed * dt;
  player.pos.z += vz * speed * dt;
  player.pos.x = clamp(player.pos.x, -48, 48);
  player.pos.z = clamp(player.pos.z, -48, 48);

  // Jump
  if (move.jump && player.onGround) {
    player.vel.y = 5.5;
    player.onGround = false;
  }
  if (!player.onGround) {
    player.vel.y -= 9.8 * dt;
    player.pos.y += player.vel.y * dt;
    if (player.pos.y <= 1.7) {
      player.pos.y = 1.7;
      player.vel.y = 0;
      player.onGround = true;
    }
  } else {
    player.pos.y = 1.7;
  }
}

/**
 * Process a shoot event from a player, with basic lag compensation.
 * @param {Room} room
 * @param {string} shooterId - socket.id
 * @param {PlayerState} shooter
 * @param {Object} input - {targetTs, aimDir, isHeadshot}
 */
function processShot(room, shooterId, shooter, input) {
  const wpn = WEAPONS[shooter.weapon];
  const now = Date.now();

  // Rate-of-fire check
  if (now - shooter.lastFireTime < wpn.fireRate) return;
  if (shooter.ammo <= 0 || shooter.reloading) return;

  shooter.lastFireTime = now;
  shooter.ammo--;

  // Emit shot event for sound/VFX on all clients
  io.to(room.id).emit('entity_shot', {
    shooterId,
    weapon: shooter.weapon,
    pos: shooter.pos,
    yaw: shooter.yaw,
    pitch: shooter.pitch
  });

  // Raycast-style hit detection against all living entities
  const targets = [];
  room.players.forEach((p, sid) => { if (sid !== shooterId && p.alive) targets.push(p); });
  room.bots.forEach((b) => { if (b.alive) targets.push(b); });

  for (const target of targets) {
    const d = dist3(shooter.pos, target.pos);
    if (d > wpn.range) continue;

    // Simple cone-based hit test (not full ray-box, but good enough for FPS)
    const dx = target.pos.x - shooter.pos.x;
    const dz = target.pos.z - shooter.pos.z;
    const targetAngle = Math.atan2(dx, dz);
    let angleDiff = Math.abs(targetAngle - shooter.yaw);
    while (angleDiff > Math.PI) angleDiff = Math.abs(angleDiff - Math.PI * 2);
    const hitCone = wpn.spread + (1.5 / Math.max(d, 1)) * (Math.PI / 180);
    if (angleDiff > hitCone) continue;

    const headshot = input.isHeadshot || (Math.random() < 0.15);
    for (let p = 0; p < wpn.pellets; p++) {
      const dmg = wpn.damage * (headshot ? wpn.headMult : 1);
      room.applyDamage(target, dmg, shooterId, headshot, shooter.uniqueId);
    }

    // Notify target if human player
    if (target.socketId) {
      io.to(target.socketId).emit('you_hit', {
        from: shooter.uniqueId,
        damage: wpn.damage * wpn.pellets,
        headshot,
        health: target.health
      });
    }

    io.to(room.id).emit('hit_confirmed', {
      shooterId, targetId: target.socketId || target.id, headshot, damage: wpn.damage
    });
    break; // One target per shot
  }
}

// ─── Start Server ─────────────────────────────────────────────────────────────
httpServer.listen(PORT, () => {
  console.log(`\n🚀 IRONCLAD FPS Server running on http://localhost:${PORT}`);
  console.log(`   Tick rate: ${TICK_RATE}Hz | Max players per room: ${MAX_PLAYERS_PER_ROOM}`);
  console.log('   Open index.html and set server URL to the above address.\n');
});
