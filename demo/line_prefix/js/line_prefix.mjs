// For the purposes of this demo we ignore errors and backpressure.

import { createReadStream, createWriteStream } from 'node:fs';

const input = createReadStream('in.txt', {encoding: 'utf8'});
const output = createWriteStream('out.txt', {encoding: 'utf8'});
const prefix = '> ';
let atLineStart = true;

input.on('data', (text) => {
  if (text.length === 0) return;

  // Prefix positions after LF inside the chunk. Carry a final LF to the next chunk.
  const prefixed = text.replace(/\n(?=.)/gs, `\n${prefix}`);
  output.write(atLineStart ? prefix + prefixed : prefixed);
  atLineStart = text.endsWith('\n');
});

input.on('close', () => {
  output.close();
});
