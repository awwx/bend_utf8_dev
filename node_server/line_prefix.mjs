import { createServer } from 'node:http';
import { pipeline, Transform } from 'node:stream';

const prefix = '> ';
const port = 8000;

const server = createServer((request, response) => {
  if (request.method !== 'POST') {
    response.writeHead(405, { Allow: 'POST' });
    response.end();
    return;
  }

  request.setEncoding('utf8');
  let atLineStart = true;
  const prefixLines = new Transform({
    decodeStrings: false,
    transform(text, _encoding, callback) {
      if (text.length === 0) {
        callback();
        return;
      }

      // Prefix characters that follow LF within this chunk. Carry a final LF
      // into the next chunk so that a trailing LF adds no prefix by itself.
      const prefixed = text.replace(/\n(?=.)/gs, `\n${prefix}`);
      const output = atLineStart ? prefix + prefixed : prefixed;
      atLineStart = text.endsWith('\n');
      callback(null, output);
    },
  });

  response.setHeader('Content-Type', 'text/plain; charset=utf-8');
  pipeline(request, prefixLines, response, (error) => {
    if (error && !request.aborted) console.error(error);
  });
});

server.listen(port, () => {
  console.log(`Line prefix server listening on port ${port}`);
});
