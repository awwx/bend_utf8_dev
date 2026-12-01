// As in the reference, the demo assumes successful I/O and ignores backpressure.
import { createReadStream, createWriteStream } from 'node:fs';
import { handle, initial } from './generated.mjs';

const input = createReadStream('in.txt', { encoding: 'utf8' });
const output = createWriteStream('out.txt', { encoding: 'utf8' });
let atLineStart = initial;

input.on('data', (chunk) => {
  const [next, text] = handle(atLineStart)(chunk);
  atLineStart = next;
  if (text !== '') output.write(text);
});

input.on('close', () => {
  output.close();
});
