Our goal for `../Spec.lean` is to write a declarative and property
based specification for streaming UTF-8 decoding.

Thus we strive to describe the specification in terms the conditions
under which the output is correct instead of specification by using a
reference alogorithm.

We check our specification by showing for example as applicable that
the outcome as constrained by our properties has exactly one outcome,
or at most one outcome, etc.

From the repository root, run `./build Bereston.UTF8.Spec` to build the
specification without compiling downstream modules.
