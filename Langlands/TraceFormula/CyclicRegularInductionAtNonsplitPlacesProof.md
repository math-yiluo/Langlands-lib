# Cyclic automorphic induction at two non-split places

`cyclicRegularInductionAtNonsplitPlaces` proves
`CyclicRegularInductionAtNonsplitPlacesStatement.{uF, uE, uV, uW}` with
independent universes for the fields and representation spaces. Let \(E/F\)
be cyclic of prime degree \(\ell\) and unramified at infinity. The given
cuspidal class over \(E\) has unitary central character and supercuspidal
components above two distinct non-split places \(v_0,v_1\) of \(F\). At the
first place each nontrivial Galois conjugate has a different local class
from the original one. The theorem obtains a weakly induced cuspidal class
over \(F\), allowing ramification at either place.

The proof applies `cyclicRegularInductionAtNonsplitPlacesReduction` to four
local results. At unramified non-split places outside the exceptional set,
`cyclicInductionFundamentalLemma` supplies spherical matching in residue
characteristic greater than \((m+1)\ell\), with each standard maximal compact
subgroup of volume one. At \(v_0\) the condition on conjugates lets
`cyclicInductionSupercuspidalCuspFormMatching` supply matching cusp forms.
At \(v_1\), `cyclicInductionSupercuspidalEllipticTest` supplies matched
tests with regular elliptic support downstairs and regular elliptic image
of the support upstairs under restriction of scalars.

At the other non-split places in the finite level set the comparison uses
`cyclicInductionGenericUnitaryNonvanishingLift_of_inputs`. The decomposition
from `localFieldUnitaryGenericExhaustion` gives twists of square-integrable
blocks. The reduction lifts the blocks by `cyclicInductionDiscreteSeriesLift`
and combines their twists by `cyclicInductionInducedLift`.
`inducedKappaTwistedCharacterNonvanishing` gives a test supported on the
regular semisimple set with nonzero twisted trace. The local representation
spaces here use the respective field universes `uF` and `uE`, so the universe
of the blocks is `max uE uE = uE`.

The trace identity used in the reduction compares the simple trace formula for
\(\mathrm{GL}_{m+1}\) over \(E\) with the simple trace formula for
\(\mathrm{GL}_{(m+1)\ell}\) over \(F\) weighted by the norm-kernel character of
the determinant. The cusp forms at the first non-split place have vanishing
constant terms. The spherical comparison outside a finite set isolates the
cuspidal classes weakly induced from the given class. At the second non-split
place the elliptic tests give the same nonzero trace on each conjugate of the
upper component. Their sum, multiplied by the nonzero scalar in the trace
identity, forces the family of cuspidal terms on the \(F\)-side to contain a member.

The comparison follows Henniart and Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)* (1995), §7.7 and §§8.10–8.13. The deduction
from the local identity adapts the elliptic-test nonvanishing argument of §8.12,
printed p. 178, to the finite spectral sum for the given cuspidal class.
