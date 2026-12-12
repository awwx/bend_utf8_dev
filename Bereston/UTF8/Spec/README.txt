From the repository root, build the UTF-8 components with
./build Bereston.UTF8.Spec Bereston.Demo.UTF8.Impl. Run ./check utf8-spec and
./check utf8-impl as a non-root Linux user with elan and bubblewrap.
Each check stages its sources in a fresh workspace and accepts --paranoid.

The challenges are in Bereston/UTF8/Spec/ and Bereston/Demo/UTF8/Impl/.
Their check configurations are comparator/utf8-spec.json and
comparator/utf8-impl.json.

The bereston website repository builds the documentation. See its
site/README.md under UTF-8 specification.
