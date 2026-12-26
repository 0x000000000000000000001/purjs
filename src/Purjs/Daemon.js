// Node.js fallback stubs for Purjs.Daemon (persistent daemon requires purjs-native).
export const isDaemonSupported = false;

export const daemonEnvEnabled = () => false;

export const isInteractiveStderr = () => false;

export const exitProcessArena = () => {};

export const currentWorkingDir = () => process.cwd();

export const defaultSocketPath = () => '/tmp/purjs-daemon.sock';

export const daemonStart = () => () => ({
  ok: false,
  alreadyRunning: false,
  message: 'purjs daemon requires the native purjs-native binary',
});

export const daemonStop = () => () => ({
  ok: false,
  wasRunning: false,
  message: 'purjs daemon requires the native purjs-native binary',
});

export const daemonStatus = () => () => ({
  running: false,
  message: 'purjs daemon requires the native purjs-native binary',
});

export const daemonClientBuild = () => () => () => ({
  fallback: true,
  exitCode: 0,
});

export const daemonBind = () => () => ({
  ok: false,
  error: 'purjs daemon requires the native purjs-native binary',
  server: null,
});

export const daemonAccept = () => () => ({
  kind: 'eof',
  cwd: '',
  args: [],
  conn: null,
});

export const daemonReplyStatus = () => () => () => () => {};
export const daemonReplyStop = () => () => {};
export const daemonReplyBuild = () => () => () => () => () => {};
export const daemonCloseServer = () => () => {};

export const runCapturedInDirImpl = () => (action) => () => ({
  exitCode: action()(),
  stdout: '',
  stderr: '',
});

export const newLatch = () => ({});
export const signalLatch = () => () => () => () => {};
export const waitLatch = () => () => ({ ok: true, error: '' });
export const exitWithCode = (code) => () => {
  process.exit(code);
};
