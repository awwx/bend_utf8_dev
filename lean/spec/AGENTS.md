Our goal for `UTF8_Spec.lean` is to write a declarative and property
based specification for streaming UTF-8 decoding.

Thus we strive to describe the specification in terms the conditions
under which the output is correct instead of specification by using a
reference alogorithm.

We check our specification by showing for example as applicable that
the outcome as constrained by our properties has exactly one outcome,
or at most one outcome, etc.

Running the `build` script in the repo root builds this project and
the downstream projects that `UTF8_Spec.lean`.
