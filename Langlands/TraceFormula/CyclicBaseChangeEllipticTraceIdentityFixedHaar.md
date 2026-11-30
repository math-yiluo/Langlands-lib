# The elliptic conclusion from the fixed-Haar trace relation

Module `Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityFixedHaar`, namespace
`Langlands.TraceFormula`. It defines the proposition
`CyclicBaseChangeFixedHaarTraceRelation` and proves the implication
`CyclicBaseChangeEllipticConclusion.of_fixedHaar`. It does not prove the relation.

## Setting

`K` and `L` are number fields in one universe with compact adele quotients, `L` is a
`K`-algebra, `σ` is a `K`-algebra automorphism of `L` with `IsCyclicAlgebra σ l`, and
`r` is a natural number. `R` and `T` are cuspidal operator realizations of `GL_{r+1}` over
`K` and `L`, with cuspidal spectral presentations `D` of `R` and `P` of `T`. `v` is a
finite place of `K` and `w` a place of `L` above `v`. The local component
`D.localComponent v` is assumed admissible (`hπ`).

The completion `K_v` carries the local field structure of `CompletionPadic.topologicalData v`
and `K_v ⊗_K L` its module topology over `K_v`; both general linear groups carry their
Borel measurable structures. `σ_v = id ⊗ σ` is the induced `K_v`-algebra automorphism of
`K_v ⊗_K L`, and `τ` is the representation of `GL_{r+1}(K_v ⊗_K L)` obtained from
`P.localComponent w` by composition with `tensorComponentMap (r + 1) v w`.

## The relation

`CyclicBaseChangeFixedHaarTraceRelation hσ P D hπ w` asserts that `τ` is admissible and that
there exist a `SigmaIntertwiner` `A` of `τ` for `σ_v`, Haar measures `μF` on
`GL_{r+1}(K_v)` and `μE` on `GL_{r+1}(K_v ⊗_K L)`, and complex numbers `a`, `b` with
`b ≠ 0`, such that

`b · twistedDistribution μE τ _ A φ = a · Character.distribution μF π_v _ f`

for all Schwartz–Bruhat functions `φ`, `f` with `IsEllipticNormTestPair σ_v l μF μE φ f`,
where `π_v` is the representation of `D.localComponent v`. The test pairs are those of
`Langlands.BaseChange.EllipticTraceIdentityConstant`: `φ` supported in the `σ_v`-elliptic
set, `f` supported in the regular elliptic set with determinants in the norm image, and
`φ`, `f` concordant for `μF`, `μE`. The measures and the two constants are part of the
existential; nothing is asserted about `a`.

## The implication

`CyclicBaseChangeEllipticConclusion.of_fixedHaar` assumes in addition that `w` is the only
place of `L` above `v`, that `P.localComponent w` is supercuspidal, and
`TwistedSupercuspidalEllipticNonvanishingStatement` at the universe of the fields. It
concludes `CyclicBaseChangeEllipticConclusion σ l v w P D`, the conclusion of
`CyclicBaseChangeEllipticTraceIdentityStatement` for these data: `π_v` is admissible and
`HasEllipticTraceIdentity σ_v l π_v _ τ` holds.

Proof. `isCyclicAlgebra_localGalois` shows that `σ_v` makes `K_v ⊗_K L` a cyclic algebra
of degree `l`. Supercuspidality of the local component gives an irreducible supercuspidal
representation of `GL_{r+1}(L_w)`, and
`exists_sigmaEllipticSupported_twistedDistribution_ne_zero_uniquePlace` gives a
Schwartz–Bruhat function supported in the `σ_v`-elliptic set whose twisted trace against
`A` for `μE` is nonzero. `HasEllipticTraceIdentity.of_fixedHaar` then turns the relation
into the identity for all Haar measures with one nonzero constant.
