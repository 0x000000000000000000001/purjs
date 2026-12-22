# Task list API

**PureScript routing & domain types. Native Node.js HTTP. Persistent JSON storage.**

Create a task, mark it done, restart the server: your data is still there.
This example runs with **only `purjs` and Node.js 20+** (zero Spago dependencies, zero npm dependencies).

- **PureScript application code** ([Task.Types](src/Task/Types.purs), [Task.Router](src/Task/Router.purs), [Main](src/Main.purs)): ADTs, HTTP routing, validation, and request dispatch.
- **Persistent storage** ([Task.Store](src/Task/Store.js)): atomic JSON file store with zero external dependencies.
- **Native Node.js HTTP** ([Server.Http](src/Server/Http.js)): `node:http` server with graceful `SIGINT`/`SIGTERM` shutdown (`STOPPED`).

## Build and run

```bash
cd examples/task-list-api
purjs --main Main && node output/Main/main.mjs
```

Single-file bundle mode:

```bash
purjs --main Main --bundle-only && node output/Main/main.bundle.mjs
```

Expected startup line:

```text
LISTENING http://127.0.0.1:8080
```

Configure with `HOST`, `PORT` (`0` picks an ephemeral port), and `DB_PATH` (default `tasks.json`). Press `Ctrl+C` (or send `SIGTERM`) for a graceful shutdown printing `STOPPED`.

## Run automated end-to-end tests

```bash
node examples/task-list-api/test.mjs
```
