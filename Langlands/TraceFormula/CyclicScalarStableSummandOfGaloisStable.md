# The fixed cuspidal summand of a Galois-stable split-centre-trivial realization

Let `L/K` be a finite extension of number fields with compact adele quotient of `L`, `r : ℕ`,
`σ ∈ Gal(L/K)`, and `D : CyclicScalarCuspidalSpectra K L r σ` a decomposition of the cuspidal
`L²` spectrum `SE` of the Weil restriction `W = cyclicWeilGroup K L (r + 1)` of `GL_(r+1)` (for
its positive scalar quotient) into irreducible closed summands, with the permutation of the
summands induced by the twist by `σ`
(`Langlands/TraceFormula/CyclicScalarCuspidalSpectralComparison.lean`).

`CyclicScalarStableSummandOfGaloisStableStatement K L r σ D U` says: for a cuspidal realization
`U` of `GL_(r+1)` over `L` whose class is fixed by `σ` (`U.isoClass.IsGaloisStable σ`) and which is
trivial on the split centre (`IsTrivialOnSplitCentre U`), there is exactly one summand `Q` in
`D.twisted` with `D.perm Q = Q` for which some linear map `Φ : U.Space →ₗ[ℂ] SE` sends each vector
`f` to the class of the function `f` induces on the positive rational quotient of `W`
(`IsWeilFormClass K L r Z zE (Φ f) (U.realization.toContinuous f)`, with `Z` the multiplicative
group and `zE = weilGeneralLinearScalarMap K L r`) and has image with closure `Q`.

This is the statement `CyclicScalarStableSummandStatement` of
`Langlands/TraceFormula/CyclicScalarStableSummand.lean` with the Galois stability of the class of
`U` as hypothesis, in place of a weak base change from `K` together with the recovery premise
from which that file derives the stability.

`cyclicScalarStableSummandOfGaloisStable` proves it as in that file: triviality on the split
centre makes every vector of `U` descend to the positive rational quotient
(`generalLinearCuspidalForm_descends_of_splitCentre` with `descends_iff`), and
`weilCuspidalStableSummandSelection` (`Langlands/TraceFormula/WeilCuspidalStableSummandSelection.lean`)
selects the unique fixed summand. The proof is elaborated with `AffineWeil.groupScheme` locally
irreducible; the statement is a separate definition elaborated without that attribute.
