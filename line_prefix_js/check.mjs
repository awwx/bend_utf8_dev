import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { StringDecoder } from 'node:string_decoder';
import { test } from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { handle, initial } from './generated.mjs';

const smallCases = [
  ['empty', '', ''],
  ['consecutive and trailing LF', '\n\nA\n', '> \n> \n> A\n'],
  ['CRLF and CR', 'a\r\n\r\nb\rc', '> a\r\n> \r\n> b\rc'],
  ['supplementary and NUL', '😀\n𐍈\0', '> 😀\n> 𐍈\0'],
  ['malformed before LF', [0x61, 0xe2, 0x82, 0x0a, 0xed, 0xa0, 0x80], '> a�\n> ���'],
  ['truncated at EOF', [0x61, 0x0a, 0xf0, 0x9f, 0x98], '> a\n> �'],
];
const readSize = 64 * 1024;
const padding = 'x'.repeat(readSize - 1);
const fileCases = [
  ...smallCases,
  ['LF at read boundary', padding + '\n😀\n', '> ' + padding + '\n> 😀\n'],
  ['supplementary across read boundary', padding + '😀\n', '> ' + padding + '😀\n'],
  ['malformed across read boundary',
    Buffer.concat([Buffer.from(padding), Buffer.from([0xe2, 0x82, 0x0a, 0x61])]),
    '> ' + padding + '�\n> a'],
  ['LF-heavy read', '\n'.repeat(readSize), '> \n'.repeat(readSize)],
];

function* partitions(bytes) {
  if (bytes.length === 0) {
    yield [];
    return;
  }
  for (let end = 1; end <= bytes.length; end++) {
    const first = bytes.subarray(0, end);
    for (const more of partitions(bytes.subarray(end))) {
      yield [first, ...more];
    }
  }
}

for (const [name, input, expected] of smallCases) {
  test(`all raw partitions of ${name}`, () => {
    for (const partition of partitions(Buffer.from(input))) {
      const decoder = new StringDecoder('utf8');
      const decoded = partition.map((buffer) => decoder.write(buffer));
      decoded.push(decoder.end());
      let state = initial;
      const writes = decoded.map((chunk) => {
        const [next, text] = handle(state)(chunk);
        state = next;
        return Buffer.from(text);
      });
      assert.deepEqual(Buffer.concat(writes), Buffer.from(expected));
    }
  });
}

test('empty deliveries and delivery immediately after LF', () => {
  assert.deepEqual(handle(initial)(''), [true, '']);
  const [middle, start] = handle(initial)('abc');
  assert.equal(start, '> abc');
  assert.deepEqual(handle(middle)(''), [false, '']);
  const [nextLine, lf] = handle(middle)('\n');
  assert.equal(lf, '\n');
  assert.deepEqual(handle(nextLine)('😀'), [false, '> 😀']);
});

test('a Lean source edit changes the generated prefix', async () => {
  const path = pathToFileURL(process.env.PREFIX_VARIANT_MODULE);
  const variant = await import(path);
  assert.deepEqual(variant.handle(variant.initial)('😀\nA'), [false, '» 😀\n» A']);
});

// Observe the actual close request in a separate Node process.
const observeClose = 'data:text/javascript,' + encodeURIComponent(`
  import assert from 'node:assert/strict';
  import { WriteStream, writeFileSync } from 'node:fs';
  const write = WriteStream.prototype.write;
  const close = WriteStream.prototype.close;
  const submitted = [];
  let closed = false;

  WriteStream.prototype.write = function (text, ...args) {
    assert.equal(closed, false);
    const result = write.call(this, text, ...args);
    submitted.push(Buffer.from(text));
    return result;
  };
  WriteStream.prototype.close = function (...args) {
    assert.equal(closed, false);
    closed = true;
    writeFileSync('at-close.txt', Buffer.concat(submitted));
    return close.apply(this, args);
  };
`);

const wrapper = fileURLToPath(new URL('./run.mjs', import.meta.url));
const reference = fileURLToPath(new URL('./line_prefix.mjs', import.meta.url));

for (const [name, input, expected] of fileCases) {
  test(`files and close request for ${name}`, (t) => {
    const cwd = mkdtempSync(join(tmpdir(), 'line-prefix-js-'));
    t.after(() => rmSync(cwd, { recursive: true, force: true }));
    writeFileSync(join(cwd, 'in.txt'), Buffer.from(input));

    const handwritten = spawnSync(process.execPath, [reference], { cwd, encoding: 'utf8' });
    assert.equal(handwritten.status, 0, handwritten.error ?? handwritten.stderr);
    const referenceOutput = readFileSync(join(cwd, 'out.txt'));

    const generated = spawnSync(process.execPath, ['--import', observeClose, wrapper],
      { cwd, encoding: 'utf8' });
    assert.equal(generated.status, 0, generated.error ?? generated.stderr);
    const output = readFileSync(join(cwd, 'out.txt'));
    assert.deepEqual(readFileSync(join(cwd, 'at-close.txt')), output);
    assert.deepEqual(output, referenceOutput);
    assert.deepEqual(output, Buffer.from(expected));
  });
}
