# Bereston

Run these commands from the repository root with Elan installed.

- `./build` builds all four Lean targets. Pass one or more target names to build only those targets and their dependencies.
- `./check` runs all four Lean comparators and the Node.js integration tests.
- `./check <component> [--paranoid]` runs a single comparator. `--paranoid` adds the bundled external kernel checks.

| Build target | Check component |
| --- | --- |
| `Bereston.UTF8.Spec` | `utf8-spec` |
| `Bereston.Demo.UTF8.Impl` | `utf8-impl` |
| `Bereston.Demo.Line_Prefix.Spec` | `line-prefix-spec` |
| `Bereston.Demo.Line_Prefix.JS` | `line-prefix-js` |

Run checks as a non-root user on Linux with Bubblewrap. The full check also requires Node.js.
