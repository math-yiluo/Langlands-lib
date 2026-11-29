# The spectral comparison at a place with one place above: reduction to the split centre

Module `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonSplitCentre`, namespace
`Langlands.TraceFormula`.

## Statements

- `CyclicStableLocalComparison σ l v w P D` is the local conclusion of
  `CyclicStableCuspidalSpectralComparisonStatement`, copied verbatim, for a presentation `P`
  of the upper cusp and a finite family `D` of presentations of lower cusps. With the target's
  topology at `v`, its `σv = id ⊗ σ` and its `PiV`, it states that the following exist:
  admissibility proofs, a σv-intertwiner `A` of `PiV`, coefficients `a i` and Haar measures
  `μF`, `μE`. They satisfy `tr(PiV(φ) A) = Σ_i a i · tr π_{i,v}(f)` for all concordant `φ`, `f`
  with `φ` σv-regularly supported, `f` regularly supported and `det g` a norm wherever
  `f g ≠ 0`.
- `CyclicStableCuspidalSpectralComparisonOnSplitCentre.{u, uV, uW}` is
  `CyclicStableCuspidalSpectralComparisonStatement` for number fields `F E : Type u` in a common
  universe, with one more hypothesis: the upper cusp `T` is trivial on its split centre
  (`CuspidalPairPoles.IsTrivialOnSplitCentre T`). Its conclusion is the target's, written
  with `CyclicStableLocalComparison`.
- `CyclicStableCuspidalSpectralComparisonSplitCentreReductionStatement.{u, uV, uW}`: the
  split-centre version implies `CyclicStableCuspidalSpectralComparisonStatement.{u, u, uV, uW}`.
  The theorem `cyclicStableCuspidalSpectralComparison_of_splitCentre` proves it.

The five `AddCommGroup` instances on the form spaces are those of the target statement's
module, made local, so the copied conclusion is literally the target's.

## Source

The target is identity (6.5) of Arthur–Clozel (1989), *Simple algebras, base change, and the
advanced theory of the trace formula*, Chapter 1, §6.3(b), printed p. 57, at the place with
one place above. There the comparison of trace formulas is carried out with all central
characters assumed trivial (printed p. 56). The reduction in this module is a derived
normalization in that direction: a unitary twist by a norm power makes the cusp trivial on
its split centre, and the local identity for the twisted cusp gives the one for the original
cusp.

## Proof

**Normalization.** Let `T` be as in the target: unitary central character, `σ`-stable class,
supercuspidal above `v₁` and `v₂`, irreducible and admissible at `w`. By
`Langlands.Automorphic.cuspidalGaloisStableSplitCentreTwist` (module
`Langlands.Automorphic.HeckeTwist.NormPowerArithmeticTransport`) there is a real `t` such that
`χ = ‖·‖_F^(t i)` is unitary. For this `t`, the twist `T'` of `T` by `‖det‖_E^(t i)` is trivial
on the split centre and has `σ`-stable class. The norm pullback of `‖·‖_F^s` is `‖·‖_E^s`
(`normComp_normPower`): by the published `ideleClassNorm_mk` and `full_ideleNorm`, the idelic
norm map preserves the normalized absolute value. So `T'` is the twist of `T` by
`χ ∘ N ∘ det`. It has unitary central character
(`cuspidalSplitCentreUnitaryCentralCharacter`). The twisted presentation
`P' = P.heckeDeterminantTwist (χ ∘ N)` keeps supercuspidality above `v₁`, `v₂`
(`heckeDeterminantTwistSupercuspidal`) and irreducibility and admissibility at `w`
(`heckeDeterminantTwist_localComponent_isIrreducible_iff`, `_isAdmissible_iff`).

**The split-centre comparison.** Applying the hypothesis to `T'` and `P'` gives `k`, cusps
`S' i` over `F` and presentations `D' i`, with the local comparison for `P'` and `D'`. The
lower family of the conclusion is `S i = S' i ⊗ (χ⁻¹ ∘ det)` with presentations
`D i = D' i ⊗ χ⁻¹`. Their properties:

- unitary central character: `χ⁻¹^(r+1) · ω_i` is unitary when `ω_i` and `χ` are
  (`heckeDeterminantTwist_hasCentralCharacter`, `norm_inv_pow_mul_apply`);
- weak base change: the published
  `CuspidalOperatorRealization.heckeDeterminantTwist_isWeakBaseChangeOf` with `χ⁻¹` turns
  `T'` and `S' i` into `T' ⊗ (χ⁻¹ ∘ N ∘ det)` and `S i`. The first is `T`, because
  `(χ⁻¹) ∘ N = (χ ∘ N)⁻¹` (`normComp_inv`) and twisting by `ν` then by `ν⁻¹` returns the
  realization (`heckeDeterminantTwist_heckeDeterminantTwist_inv_cuspidal`, from the published
  `OperatorRealization.heckeDeterminantTwist_heckeDeterminantTwist_inv`);
- irreducibility and admissibility at `v`: the twist lemmas above.

**Removing the local twist.** `CyclicStableLocalComparison.of_heckeDeterminantTwist` turns the
local comparison for `P'` and `D'` into the local comparison for `P` and `D`. Let `ω` be the
component of `χ` at `v`, `χF = ω ∘ det` on `GL_{r+1}(F_v)` and `χE = ω ∘ N ∘ det` on
`GL_{r+1}(F_v ⊗_F E)`.

- The local component of `P'` at `w`, read on `GL_{r+1}(F_v ⊗_F E)`, is equivalent to
  `PiV ⊗ χE`. This uses the twisted component equivalences
  (`heckeDeterminantTwistLocalComponentEquiv`, `heckeDeterminantTwistRepresentationEquiv`),
  `HeckeCharacter.normComp_finiteComponent`, and the identity
  `N_{F_v ⊗ E / F_v} = N_{E_w / F_v}` at the single place above `v` (via
  `completedTensorComparison` and `norm_pi`).
- The local component of `D' i` at `v` is equivalent to `π_{i,v} ⊗ χF`, because
  `π_{i,v} ≅ π'_{i,v} ⊗ χF⁻¹` and `twist_twist_inv`.
- Admissibility transfers along these equivalences and through twists by characters with
  open kernel (`isAdmissible_iff_of_equiv`, `isAdmissible_twist_iff`).
- The σv-intertwiner is transported (`SigmaIntertwiner.transport`). Twisted and ordinary
  traces are unchanged (`twistedDistribution_eq_of_equivalent`,
  `Character.distribution_eq_of_equiv`).

This gives the identity for the pair `(PiV ⊗ χE, π_{i,v} ⊗ χF)` with the same coefficients and
measures. Then `regularTraceSumDeterminantUntwist` (module
`Langlands.TraceFormula.RegularTraceSumDeterminantUntwist`) removes the compatible twists. It
returns a σv-intertwiner `A` of `PiV` with the identity for `(PiV, π_{i,v})`, the same
coefficients and the same Haar measures. The local tensor algebra is cyclic of degree `l` by
`cyclicAlgebraBaseChange`.

The degree `l` is not restricted, and the hypotheses other than unitarity, `σ`-stability, the
local conditions at `v₁`, `v₂`, `w`, and the splitting conditions are passed through unchanged.
The reduction is exact on the original presentation `P` and on the original cusp `T`.
