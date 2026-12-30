import Langlands.Stabilization.TwistedElliptic.SpecialPrenormComparison
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormReduction
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.CriterionRational

/-! # Comparison of special prenorms under stable transport -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer PrenormTransport

universe u

namespace TwistedInnerForm

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)

/-- Labesse III.4.9 for two specified special prenorms. The special pairs
witnessing stable conjugacy may differ from the ones realizing the prenorms. -/
theorem stable_iff_stablyConjugateSpecial
    (hG : IsConnectedReductive G) {p s : rationalPoints G} {q r : Geom L.group}
    (hpq : D.SpecialPrenorm p q) (hsr : D.SpecialPrenorm s r) :
    StablyConjugate hG θ p s ↔ D.StablyConjugateSpecial q r := by
  obtain ⟨A, hAq, hA, hp⟩ := hpq
  obtain ⟨B, hBr, hB, hs⟩ := hsr
  rw [LPair.stable_iff_equivalent D p s hG A B hp hs]
  refine ⟨fun h => ⟨A, B, hAq, hBr, hA, hB, h⟩, ?_⟩
  rintro ⟨A', B', hA'q, hB'r, hA', hB', h'⟩
  have E := LPair.equivalent_equivalence D
  have e₁ := LPair.equivalent_of_special specialCentre A A' hA hA' (hAq.trans hA'q.symm)
  have e₂ := LPair.equivalent_of_special specialCentre B' B hB' hB (hB'r.trans hBr.symm)
  exact E.trans (E.trans e₁ h') e₂

/-- The transporter `x ψ(t)` for the second rational point gives exactly the
original special point. The change of cochain on the left belongs to `I`. -/
theorem specialPrenorm_of_stablyConjugate (hG : IsConnectedReductive G)
    {p s : rationalPoints G} (hst : StablyConjugate hG θ p s)
    {q : Geom L.group} (hpq : D.SpecialPrenorm p q) : D.SpecialPrenorm s q := by
  obtain ⟨t, ht, hstable⟩ := hst
  obtain ⟨A, hq, hA, x, hx, ha⟩ := hpq
  let y := x * geomIso D.groupIso t
  have hy : D.translate y (geometricPoint s) = A.point := by
    rw [← ht, ← hx, translate, translate, phi_endpoint, ← TwistedSpace.conj_mul]
    dsimp only [y]
    rw [mul_inv_rev, mul_inv_cancel_left]
  have hratio (σ : Gal F) : D.translatedCochain y σ * (A.a σ)⁻¹ ∈ L.I A.point := by
    have he : D.translatedCochain y σ * (A.a σ)⁻¹ =
        x * geomIso D.groupIso (TwistedConjugacy.boundary (Gal F) t σ) * x⁻¹ := by
      rw [← ha]
      dsimp only [translatedCochain, y, TwistedConjugacy.boundary]
      rw [smul_mul', map_mul, map_inv, D.group_descent]
      group
    rw [he, ← hx, translate, I_conj, inv_inv, ← mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel_right, ← I_phi hG p D]
    exact hstable σ
  have hmem (σ : Gal F) : D.translatedCochain y σ ∈ L.J A.point := by
    have hIJ := (specialCentre L A.point A.quasiSemisimple).1
    simpa only [inv_mul_cancel_right] using (L.J A.point).mul_mem (hIJ (hratio σ)) (A.mem σ)
  have hdesc : D.Descent A.point (D.translatedCochain y) := by
    rw [← hy]
    exact ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint s) y).mp ⟨s, rfl⟩
  let B : LPair D := ⟨A.point, A.quasiSemisimple, D.translatedCochain y,
    D.translatedCochain_isLocallyConstant y, hmem, D.defect_translatedCochain y, hdesc⟩
  refine ⟨B, hq, ⟨hA.1, ?_⟩, y, hy, rfl⟩
  intro σ
  obtain ⟨c, hc, hct⟩ := hA.2 σ
  let b := D.translatedCochain y σ * (A.a σ)⁻¹
  refine ⟨b * c, (L.I A.point).mul_mem (hratio σ) hc, ?_⟩
  intro w hw
  change D.translatedCochain y σ * w * (D.translatedCochain y σ)⁻¹ = _
  calc _ = b * (A.a σ * w * (A.a σ)⁻¹) * b⁻¹ := by unfold b; group
    _ = b * (c * w * c⁻¹) * b⁻¹ := by rw [hct w hw]
    _ = _ := by group

/-- Stable conjugacy and existence at the first point are necessary and
sufficient for equivalent special prenorms. -/
theorem haveEquivalentSpecialPrenorms_iff (hG : IsConnectedReductive G)
    (p s : rationalPoints G) :
    D.HaveEquivalentSpecialPrenorms p s ↔
      StablyConjugate hG θ p s ∧ ∃ q : Geom L.group, D.SpecialPrenorm p q := by
  constructor
  · rintro ⟨q, r, hpq, hsr, h⟩
    exact ⟨(D.stable_iff_stablyConjugateSpecial hG hpq hsr).mpr h, q, hpq⟩
  · rintro ⟨h, q, hpq⟩
    have hsq := D.specialPrenorm_of_stablyConjugate hG h hpq
    exact ⟨q, q, hpq, hsq, (D.stable_iff_stablyConjugateSpecial hG hpq hsq).mp h⟩

end TwistedInnerForm

/-- Comparison on the special prenorm locus, with quasi-split existence separated. -/
theorem specialPrenormComparison : SpecialPrenormComparisonStatement.{u} := by
  intro F _ _ G hG θ L D
  exact ⟨fun _ _ h _ hq => D.specialPrenorm_of_stablyConjugate hG h hq,
    fun _ _ _ _ hp hs => D.stable_iff_stablyConjugateSpecial hG hp hs,
    fun p s _ _ => D.haveEquivalentSpecialPrenorms_iff hG p s,
    fun p => ⟨fun h => h.1, fun h => ⟨h, specialInner hG θ L D p⟩⟩⟩

end Langlands.Stabilization.TwistedElliptic
