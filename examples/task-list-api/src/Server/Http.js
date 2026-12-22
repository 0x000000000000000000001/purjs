import http from 'node:http';

export const envOr = (key) => (fallback) => () => {
  const val = process.env[key];
  return val !== undefined && val !== '' ? val : fallback;
};

export const pureEff = (x) => () => x;

export const bindEff = (eff) => (k) => () => k(eff())();

export const serve = (host) => (portStr) => (handler) => () => {
  const port = Number.parseInt(portStr, 10) || 0;
  const server = http.createServer((req, res) => {
    const chunks = [];
    req.on('data', (c) => chunks.push(c));
    req.on('end', () => {
      const urlPath = (req.url || '/').split('?')[0];
      const body = Buffer.concat(chunks).toString('utf8');
      const response = handler({
        method: (req.method || 'GET').toUpperCase(),
        path: urlPath,
        body,
      })();
      if (response.status === 204) {
        res.writeHead(204);
        res.end();
      } else {
        res.writeHead(response.status, { 'content-type': 'application/json; charset=utf-8' });
        res.end(response.body);
      }
    });
  });

  const shutdown = () => {
    server.close(() => {
      console.log('STOPPED');
      process.exit(0);
    });
  };
  process.once('SIGINT', shutdown);
  process.once('SIGTERM', shutdown);

  server.listen(port, host, () => {
    const addr = server.address();
    console.log(`LISTENING http://${addr.address}:${addr.port}`);
  });
};
