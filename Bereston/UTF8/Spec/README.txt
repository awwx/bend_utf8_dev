From the repository root, build the UTF-8 components with
./build Bereston.UTF8.Spec Bereston.Demo.UTF8.Impl. Run ./check utf8-spec and
./check utf8-impl as a non-root Linux user with elan and bubblewrap.
Each check stages its sources in a fresh workspace and accepts --paranoid.

The challenges are in Bereston/UTF8/Spec/ and Bereston/Demo/UTF8/Impl/.
Their check configurations are comparator/utf8-spec.json and
comparator/utf8-impl.json.

Run ./Bereston/UTF8/Spec/gen_doc_fragments to render the spec and helper.
The printed directory contains content.html and at_most_one/content.html.
Supply styles in the wrapping pages and serve the helper at at_most_one/
relative to the spec page.
