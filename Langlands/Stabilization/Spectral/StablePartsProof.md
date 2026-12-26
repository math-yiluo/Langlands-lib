# Proof of stability at fixed spectral labels

`stableParts` proves `StablePartsStatement`, following Mœglin–Waldspurger,
volume II, X.5.5, Corollary (i), with the local inputs given in the statement.

First consider all test products with a stably null displayed factor at
any set of places containing the ramification set. Take the complex span
of their vectors of individual twisted traces. `closureTests` consists of
all actual tests whose vectors lie in this span.

`trace_eq_zero_of_values_mem` extends vanishing to this set. By induction
on a vector in the span, it constructs inner sums at every infinitesimal
character together with a witness that their outer sum is zero. For a
generator, the single-character support is finite by the global types
of the test and semi-finiteness. Absolute summability gives the outer
sum, whose value is the full trace of the generator, zero by hypothesis.
Both kinds of summation witnesses are preserved by addition and scalar
multiplication. This argument does not exchange the summations. In
`stableParts` the vanishing on the generators is the stability of the
semi-finite combination at each set of places containing the
ramification set.

At a finite place a product transform leaves the factor unchanged. At an
infinite place, each detecting functional still vanishes after the scalar
action, so detection gives orbital vanishing there. Thus the diagonal
multiplier on vectors preserves the span by linearity. A zero test has
zero integrated operator by dual separation and the defining weak integral.
Realization of the multiplier on tests now gives `AdmitsPeaks` on
`closureTests`. Every test has finite global and infinite types by
`adelicTestTypes`. The first conclusion of `adelicMultiplierSeparation`
then gives vanishing on this set at each infinitesimal character. Its
second conclusion is not used, since the outside Hecke action is
realized only on the original products, as follows.

Insert an arbitrary outside Hecke element into a nonzero original product.
Each product in the prescribed span at the enlarged set retains the null
factor. Thus the inserted test is in `closureTests`. By `trace_part_of_hecke`
its projected traces are the original projected traces multiplied by the
outside characters evaluated on that element. Their sum is zero by the
preceding paragraph and `hasSum_trace_parts`. Only finitely many of the
original projected traces are nonzero, so linear independence of algebra
homomorphisms forces each to vanish. The zero test case follows directly
from its integrated operator.

Conversely sum the vanishing projected traces at the given test using
`hasSum_trace_parts`, and then sum the resulting zeros over infinitesimal
characters.
