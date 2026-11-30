# The elliptic twisted trace identity from Hecke trace comparisons on regular pairs

Notation as in `Langlands/TraceFormula/CyclicBaseChangeFixedHaarOfSphericalComparison.md`: `L/K`
is a cyclic extension of number fields in one universe with generator `σ` of degree `l`
(`IsCyclicAlgebra σ l`), `v` a finite place of `K` and `w` a place of `L` above it, `T` a cuspidal
realization of `GL_(r+1)` over `L` with a presentation `P`, `σ_v = id ⊗ σ` on `E_v = K_v ⊗_K L`, and
`τ = (P.localComponent w).representation ∘ tensorComponentMap (r + 1) v w`.

This module is the analogue of that file for Hecke-weighted trace comparisons
(`HasCuspidalHeckeTraceComparison`, `Langlands/TraceFormula/CuspidalHeckeTraceAssembly.lean`) on
the family `RegularNormConcordantPair σ_v l μF μE`
(`Langlands/TraceFormula/CyclicStableCuspidalHeckeExpansionStatement.lean`) of concordant pairs
`(φ, f)` with `φ` σ-regularly supported, `f` regularly supported, and norm determinants on the
support of `f`. This is the form of the conclusion of
`CyclicStableCuspidalHeckeExpansionStatement`. Every elliptic norm test pair
(`IsEllipticNormTestPair`) is such a pair, because elliptic support implies regular support
(`IsEllipticSupported.isRegularSupported`, `IsSigmaEllipticSupported.isSigmaRegularSupported`).

## The comparison datum

`CyclicBaseChangeHeckeExpansionAt hσ P w` says that there are an admissibility proof `hτ` of `τ`,
an intertwiner `A : SigmaIntertwiner σ_v (r + 1) τ`, and Haar measures `μF` on `GL_(r+1)(K_v)` and
`μE` on `GL_(r+1)(E_v)` such that `HasCuspidalHeckeTraceComparison.{u, u, uV, uW, u, u, u, u}` holds
at `v` for `T`, `P`, `μF`, the test family `RegularNormConcordantPair σ_v l μF μE`, the lower
components `f` of the pairs and the twisted terms `twistedDistribution μE τ hτ A φ`. The function
`tensorComponentMap (r + 1) v w` is the matrix map of the evaluation at `w` of `finiteTensorMap v`,
as in the statement of `CyclicStableCuspidalHeckeExpansionStatement`.

## The reduction at `v`

`CyclicBaseChangeFixedHaarTraceRelation.of_heckeExpansion`: assume
`CyclicCuspidalFiberStatement.{u, u, uV, uV}`. Let `R` be a cuspidal realization over `K` with a
presentation `D` whose component at `v` is admissible and irreducible, and `T` a weak base change
of `R`. Then `CyclicBaseChangeHeckeExpansionAt hσ P w` implies
`CyclicBaseChangeFixedHaarTraceRelation hσ P D hπ w` with multiplier `b = 1`.

Proof. As for `CyclicBaseChangeFixedHaarTraceRelation.of_sphericalComparison`, without the passage
from spherical to Hecke comparisons: `cuspidalHeckeTraceAssembly` gives
`twisted x = Σ i, a i * tr (D' i).localComponent v (f x)` for every regular norm concordant pair `x`.
An elliptic norm test pair `(φ, f)` is such a pair, and the ordinary summands `S i` are
norm-trivial determinant twists of `R` by the fibre statement
(`CyclicStableDescentReduction.exists_sameResidueDegreePowers`,
`CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_finiteOrderDeterminantTwist`), so
`normTrivialDeterminantTrace` makes their traces at `f` equal to the trace of the component of `D`.
Hence `1 * twisted (φ, f) = (Σ i, a i) * tr (D.localComponent v) f`.

## The identity

`CyclicBaseChangeHeckeExpansionProducerStatement.{u, uV, uW}` says that
`CyclicBaseChangeHeckeExpansionAt hσ P w` holds for every datum of
`CyclicBaseChangeEllipticTraceIdentityStatement` with both fields in the universe `u`, with the same
hypotheses as `CyclicBaseChangeSphericalComparisonProducerStatement`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityOfSphericalComparison.lean`).

`cyclicBaseChangeEllipticTraceIdentity_of_heckeExpansion`: the fibre statement
`CyclicCuspidalFiberStatement.{u, u, uV, uV}`, elliptic nonvanishing
`TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}` and
`CyclicBaseChangeHeckeExpansionProducerStatement.{u, uV, uW}` imply
`CyclicBaseChangeEllipticTraceIdentityStatement.{u, uE, uV, uW}`. The proof is the universe
reduction `cyclicBaseChangeEllipticTraceIdentity_of_sameUniverse` with
`cyclicBaseChangeEllipticTraceIdentity_iff_withConclusion`, followed for each datum by
`CyclicBaseChangeEllipticConclusion.of_fixedHaar` applied to the relation above.
