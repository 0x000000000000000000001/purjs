import { createHash } from 'node:crypto';
import { URL } from 'node:url';

export const sha256Prefix = (input) => (len) =>
  createHash('sha256').update(input, 'utf8').digest('hex').slice(0, len);

export const extractHost = (raw) => new URL(raw).host;

export const log = (s) => () => {
  console.log(s);
};

export const concat = (a) => (b) => a + b;

export const bindEff = (eff) => (k) => () => k(eff())();
