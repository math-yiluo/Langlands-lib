# The general spectral coefficient

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §1, pp. 22–23, defines restriction on the character basis by
transposing induction in (1.10). Section 3, pp. 45–46, uses the resulting
multiplicities in (3.12) and describes the simplification almost everywhere.

For the inducing families of `SpectralMeasure`, an `Occurrence N π`
records an inducing Levi $M\subseteq N$, a discrete local class $\rho$,
a relative twist $\xi$, and an index from zero up to the multiplicity of
$\pi$ in the induced multiset, excluding the upper bound. These are the
entries of the transpose relevant to the discrete coefficients. The
function `spectralCoefficient` sums over these occurrences. Each summand
is

$$
\frac{|W_0^M|}{|W_0^N|}
\sum_{\sigma\ \text{above}\ \rho} a_{\rm disc}^M(\sigma)
  r_M^N(c(\sigma)_\xi),
$$

using `OutsideData.weight`. This groups the contribution of each
occurrence with its outside labels. The definition uses totalized sums.
`spectralCoefficient_finite` gives the finite outer formula when the
transpose row is finite. Summability over outside labels needs a separate
estimate. The support inclusion follows because the occurrence type is
empty outside the induced spectrum.

For a local discrete class the trivial twist supplies a diagonal
occurrence. The one-point diagonal twist group and the singleton induction
identity make that occurrence unique among those with $M=N$.
`spectralCoefficient_of_no_proper` therefore identifies the coefficient
with the grouped discrete coefficient whenever there is no occurrence
from a proper Levi.

For the regular-orbit calculation, `Regular` requires a bijection from
$W_0^N/W_0^M$ onto the occurrences, with matching source Weyl orders and
bijections of the global fibres preserving the discrete coefficient and
the evaluated outside ratio separately. Its almost-everywhere validity
is a representation-theoretic input. `Transport.weight_eq` proves equality
of the terms by reindexing each outside sum. `LeviSystem.weyl_mono` uses
the rational normalizer descriptions to include the smaller Weyl group in
the larger. The subgroup coset cardinality formula then cancels the common
weight. `coefficient_regular` thus recovers precisely the outside sum on
the given inducing orbit, as used on p. 49.
