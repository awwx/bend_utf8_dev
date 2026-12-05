import { createReadStream, createWriteStream } from 'node:fs';

const actions = {
  pure: (value) => () => value,
  bind: (action, next) => (streams) => next(action(streams))(streams),
  openUtf8Input: (path) => (streams) => {
    streams.input = streams.openInput(path, { encoding: 'utf8' });
  },
  openUtf8Output: (path) => (streams) => {
    streams.output = streams.openOutput(path, { encoding: 'utf8' });
  },
  onEvent: (initialState, transition) => (streams) => {
    let state = initialState;
    const dispatch = (event) => {
      state = transition(state)(event)(streams);
    };
    streams.input.on('data', (chunk) => dispatch({ tag: 'data', chunk }));
    streams.input.on('close', () => dispatch({ tag: 'inputClosed' }));
  },
  write: (text) => (streams) => {
    streams.output.write(text);
  },
  closeOutput: (streams) => {
    streams.output.close();
  },
  matchEvent: (event, data, inputClosed) => {
    switch (event.tag) {
      case 'data': return data(event.chunk);
      case 'inputClosed': return inputClosed();
      default: throw new Error(`Unknown program event: ${event.tag}`);
    }
  },
};

export function runProgram(program, { openInput = createReadStream, openOutput = createWriteStream } = {}) {
  program(actions)({ openInput, openOutput });
}
