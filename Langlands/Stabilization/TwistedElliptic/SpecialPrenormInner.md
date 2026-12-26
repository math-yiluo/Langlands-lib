# The stable centralizer at a special prenorm

Module `Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner`.

## Statement

`specialInner` proves `SpecialInnerStatement` from
[`SpecialPrenormSteps`](SpecialPrenormSteps.md) by applying
`TwistedInnerForm.special_descends_identifies` to each special prenorm.
This is the inner-form assertion of Labesse, *Stable twisted trace formula:
elliptic terms* (2004), Theorem III.4.9 (p. 509), with the descent assertion
from Lemma III.4.2 (p. 503) in the setting of Definition III.4.3 (p. 504).
There is no regularity hypothesis.
Let `F` be a field of characteristic zero, `G` a connected reductive group over `F`
with automorphism `θ`, and `D : TwistedInnerForm θ L` a twisted inner form onto the
quasi-split chart `L` (Labesse III.2), with group isomorphism
`ψ = D.groupIso : G_F̄ ≅ G*_F̄` and cochain `u = D.u`. Let `p` be a rational point of
`G`, and `A : LPair D` be an `L`-pair (III.3.2) which is special (`LPair.Special`,
III.4.3) and a prenorm of `p θ` (`LPair.IsPrenorm`, III.3.3). Then

1. The geometric stable centralizer `I_q` of `q = A.point` is the base change of
   a closed subgroup of `G*` over `F`, as expressed by `L.DescendsI A.point`.
2. For every `x` with `D.translate x p̄ = q` and `D.translatedCochain x = A.a`,
   `D.IdentifiesInner hG p q x` holds. The isomorphism `e = Int(x) ∘ ψ` maps the geometric
   stable centralizer `I_{pθ}` of `p θ` onto `I_q`, and there is a locally constant
   `c : Gal(F̄/F) → I_q(F̄)` with `e(σ t) = c_σ σ(e t) c_σ⁻¹` for all
   `t ∈ I_{pθ}(F̄)`.

These are the second conjunct of `TwistedInnerForm.SpecialPrenormConclusion`
(module `Langlands.Stabilization.TwistedElliptic.RegularPrenorm`), stated for one
special prenorm.

## Proof

Write `p̄` for the geometric point of `p`, `φ = D.phi` and `a = A.a`.
Here `φ` is the map of twisted spaces with coordinate `φ(p̄) = ψ(p̄) D.origin`.
The corresponding group isomorphism is `ψ`.

*The transported isomorphism* (`transport`, `geomIso_transport`). On geometric
points `e` is `t ↦ x ψ(t) x⁻¹`, by `comp_innerIso_hom`.

*Galois discrepancy* (`geomIso_transport_smul`). From `D.group_descent`,
`ψ(σ t) = u_σ σ(ψ t) u_σ⁻¹`. With `a_σ = x u_σ σ(x)⁻¹`, so that
`x u_σ = a_σ σ(x)`, this gives `e(σ t) = a_σ σ(e t) a_σ⁻¹` for every geometric point
`t` of `G`.

*Points of the two stable centralizers* (`mem_geomStable_iff_mem_I`). Since
`q = (x⁻¹)·φ(p̄)` for the twisted conjugation of the chart,
`PrenormTransport.I_phi` (the inner-form isomorphism carries `I_{pθ}` onto
`I_{φ(p̄)}`) and `PrenormTransport.I_conj` (twisted conjugation by `y` carries
`I` by ordinary conjugation) give `t ∈ I_{pθ}(F̄) ↔ e(t) ∈ I_q(F̄)`.

*Equality of subgroup functors* (`range_transport_eq`). Both subgroups are closed
(`stableCentralizer`, first conjunct, with base change and composition with an
isomorphism). Their sources are smooth over `F̄`
(`Centralizer.stableSmooth`, stable under base change), hence reduced.
`SubgroupFunctor.range_le_of_algClosed_points` reduces each inclusion to rational
points over `F̄`. `mem_stableInclusion_iff` and `mem_transport_range_iff` compare
these with geometric points through `geomEquiv` and `baseChangeCoeffEquiv_map`, and
the previous step concludes.

*Inner discrepancy* (`inv_conj_mem`, `exists_inner_cochain`, `identifiesInner`).
Specialness gives, for each `σ`, some `c ∈ I_q` with `a_σ t a_σ⁻¹ = c t c⁻¹` on
`I_q`. To see that `a_σ⁻¹ I_q a_σ ⊆ I_q`, take `w ∈ I_q`. Then `c⁻¹ w c ∈ I_q` and
`a_σ (c⁻¹ w c) a_σ⁻¹ = w`. For `t ∈ I_{pθ}(F̄)`, `σ t ∈ I_{pθ}(F̄)`
(`StableIndexCount.smul_mem_geomStable`), so `e(σ t) ∈ I_q`. By the discrepancy
formula, `σ(e t) = a_σ⁻¹ e(σ t) a_σ ∈ I_q`, and therefore
`e(σ t) = a_σ σ(e t) a_σ⁻¹ = c σ(e t) c⁻¹`. To make `c` locally constant, the
representative is chosen as a function of the value `a_σ`, and composed with the
locally constant cochain `a` (`IsLocallyConstant.comp`).

*Galois stability and descent* (`smul_mem_I`, `descendsI`). The same computation
shows `σ(I_q(F̄)) ⊆ I_q(F̄)` for every `σ`, since every point of `I_q` is `e(t)`
with `t ∈ I_{pθ}(F̄)`. Write `i` for the closed inclusion of `I_q`. Its Galois
translate is the canonical transport of its image
(`Descent.GaloisInvariantClosedSubgroup.galoisTransport_range_eq` from
[SemiSpecialDescentProof](SemiSpecialDescentProof.md), by
`SubgroupFunctor.descentTransport_range`). By
`GaloisPointComparison.rationalConjugate_mem_galoisTransport_iff`, the rational
points of the transport are the Galois conjugates of the rational points of
`I_q`. Since `rationalConjugate` acts on geometric points by the Galois action
(`baseChangeCoeffEquiv_rationalConjugate`), stability of `I_q(F̄)` and
`range_le_of_algClosed_points` give `range i ≤ σ(range i)` for all `σ`. Applying
this to `σ⁻¹` and transporting by `σ` gives equality. Since `F̄/F` is Galois in
characteristic zero, `Descent.GaloisInvariantClosedSubgroup.exists_descent`
yields a closed subgroup of `G*` over `F` whose base change is `i` up to an
isomorphism of sources.

Only the inner-action conjunct of `LPair.Special` is used. This gives descent
directly for a prenorm, without invoking the semi-special condition or assuming
regularity of `p θ`.
