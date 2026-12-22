import fs from 'node:fs';
import path from 'node:path';

const loadState = (dbPath) => {
  try {
    return JSON.parse(fs.readFileSync(dbPath, 'utf8'));
  } catch {
    return { nextId: 1, tasks: [] };
  }
};

const saveState = (dbPath, state) => {
  fs.mkdirSync(path.dirname(dbPath), { recursive: true });
  const tmp = `${dbPath}.${process.pid}.tmp`;
  fs.writeFileSync(tmp, JSON.stringify(state));
  fs.renameSync(tmp, dbPath);
};

export const listTasks = (dbPath) => () => {
  const state = loadState(dbPath);
  return { status: 200, body: JSON.stringify({ tasks: state.tasks }) };
};

export const createTask = (dbPath) => (rawBody) => () => {
  let parsed;
  try {
    parsed = JSON.parse(rawBody || '{}');
  } catch {
    return { status: 400, body: JSON.stringify({ error: 'invalid json' }) };
  }
  const title = typeof parsed.title === 'string' ? parsed.title.trim() : '';
  if (!title) {
    return { status: 400, body: JSON.stringify({ error: 'title is required' }) };
  }
  const state = loadState(dbPath);
  const task = { id: state.nextId++, title, done: false };
  state.tasks.push(task);
  saveState(dbPath, state);
  return { status: 201, body: JSON.stringify(task) };
};

export const markTaskDone = (dbPath) => (id) => () => {
  const state = loadState(dbPath);
  const task = state.tasks.find((t) => t.id === id);
  if (!task) {
    return { status: 404, body: JSON.stringify({ error: 'not found' }) };
  }
  task.done = true;
  saveState(dbPath, state);
  return { status: 200, body: JSON.stringify(task) };
};

export const deleteTask = (dbPath) => (id) => () => {
  const state = loadState(dbPath);
  const idx = state.tasks.findIndex((t) => t.id === id);
  if (idx < 0) {
    return { status: 404, body: JSON.stringify({ error: 'not found' }) };
  }
  state.tasks.splice(idx, 1);
  saveState(dbPath, state);
  return { status: 204, body: '' };
};
