# From transfer of factors to comparison of transporter classes

`rationalClassReduction` proves the implication `RationalClassReductionStatement`.
Unpack `HasAb` into a presenting point, factors and a pair of defects with a
cycle representing the given adelic class. Apply the factor transfer
hypothesis to those choices. The hypothesis on representatives of the
special coset puts the resulting point $y$ in that coset.

The special point condition follows by forgetting the translated cochain
equality in the prenorm data. The descent clause of `SpecialSpaceStatement`
therefore supplies a transporter at $y$ for the endpoint and a factorization
there representing the special class. Apply `TransporterClassStatement` at
this same transporter. Its cycle and local constancy clauses show that the
transferred defects define a class. Its independence clause identifies
that class with the one supplied by descent.

Finally `ToralExtension.Matches.onH0` compares the projected source cycle
and the transferred cycle by an explicit boundary. Composing with the
preceding identification gives the claimed comparison for the specified
transport.
