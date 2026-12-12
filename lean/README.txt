From lean/, run ./spec/build to prepare the shared dependencies, then
./spec/check and ./impl/check (both accept --paranoid). The checkers need
a non-root Linux user, elan, and bubblewrap with user namespaces enabled.
The repository's comparator-bwrap mounts the shared packages read-only.

The challenges are spec/UTF8_Challenge.lean and impl/Utf8ImplChallenge.lean.
The implementation challenge leaves decoder to the solution and requires
decoder_correct. Both impl scripts regenerate impl/spec/ from spec/.
Edit the originals in spec/.

./spec/gen_doc_fragments prints the directory containing content.html
and at_most_one/content.html. Supply styles in the wrapping pages and
serve the helper at at_most_one/ relative to the spec page.
