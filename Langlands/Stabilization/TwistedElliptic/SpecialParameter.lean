import Langlands.Stabilization.TwistedElliptic.RationalParameters
import Langlands.Stabilization.TwistedElliptic.PairExpansionCriterionProof

/-! # Ordinary MW parameters of special elements -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Endoscopy

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- If a special pair is equivalent to a prenorm, its point admits a special
prenorm. The cochain of the new prenorm may differ from that of the given pair. -/
theorem TwistedInnerForm.specialPrenorm_of_equivalent
    {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
    (hG : IsConnectedReductive G) {p : rationalPoints G} {B X : LPair D}
    (hB : B.Special) (hX : X.IsPrenorm p) (he : B.Equivalent X) :
    D.SpecialPrenorm p B.point := by
  obtain ⟨x, hx, ha⟩ := hX
  obtain ⟨y, hy, hyσ⟩ := he
  have ht : D.translate (y * x) (geometricPoint p) = B.point := by
    rw [translate, mul_inv_rev, TwistedSpace.conj_mul]
    change (geomChart L.twist).conj y⁻¹ (D.translate x (geometricPoint p)) = _
    rw [hx, ← hy, ← TwistedSpace.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one,
      TwistedSpace.one_left, TwistedSpace.right_one]
  have hratio (σ : Gal F) : D.translatedCochain (y * x) σ * (B.a σ)⁻¹ ∈ L.I B.point := by
    have eq : D.translatedCochain (y * x) σ = y * X.a σ * (σ • y)⁻¹ := by
      rw [← ha, translatedCochain, translatedCochain, smul_mul']
      group
    rw [eq]
    exact hyσ σ
  have hmem (σ : Gal F) : D.translatedCochain (y * x) σ ∈ L.J B.point := by
    have hIJ := (specialCentre L B.point B.quasiSemisimple).1
    simpa only [inv_mul_cancel_right] using (L.J B.point).mul_mem (hIJ (hratio σ)) (B.mem σ)
  have hdesc : D.Descent B.point (D.translatedCochain (y * x)) := by
    rw [← ht]
    exact ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint p) (y * x)).mp ⟨p, rfl⟩
  let W : LPair D := ⟨B.point, B.quasiSemisimple, D.translatedCochain (y * x),
    D.translatedCochain_isLocallyConstant _, hmem, D.defect_translatedCochain _, hdesc⟩
  refine ⟨W, rfl, ⟨hB.1, ?_⟩, y * x, ht, rfl⟩
  intro σ
  obtain ⟨c, hc, hct⟩ := hB.2 σ
  let b := D.translatedCochain (y * x) σ * (B.a σ)⁻¹
  refine ⟨b * c, (L.I B.point).mul_mem (hratio σ) hc, ?_⟩
  intro w hw
  change D.translatedCochain (y * x) σ * w * (D.translatedCochain (y * x) σ)⁻¹ = _
  calc _ = b * (B.a σ * w * (B.a σ)⁻¹) * b⁻¹ := by unfold b; group
    _ = b * (c * w * c⁻¹) * b⁻¹ := by rw [hct w hw]
    _ = _ := by group

namespace MW

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} (A : Frame L)

/-- The ordinary parameter of a special element. -/
def specialLabel (Y : SpecialData D) : Stab A D :=
  parameter mwAssociation A Y.special.choose

theorem specialLabel_eq_parameter (Y : SpecialData D) (X : LPair D)
    (hx : X.point = Y.point) (hs : X.Special) :
    specialLabel A Y = parameter mwAssociation A X := by
  apply (parameter_eq _ _ _ _).mpr
  exact LPair.equivalent_of_special specialCentre _ X Y.special.choose_spec.2 hs
    (Y.special.choose_spec.1.trans hx.symm)

theorem specialLabel_eq_iff (Y Z : SpecialData D) :
    specialLabel A Y = specialLabel A Z ↔ D.StablyConjugateSpecial Y.point Z.point := by
  constructor
  · intro e
    exact ⟨_, _, Y.special.choose_spec.1, Z.special.choose_spec.1,
      Y.special.choose_spec.2, Z.special.choose_spec.2, (parameter_eq _ _ _ _).mp e⟩
  · rintro ⟨X, W, hx, hw, hs, ht, he⟩
    rw [specialLabel_eq_parameter A Y X hx hs, specialLabel_eq_parameter A Z W hw ht]
    exact (parameter_eq _ _ _ _).mpr he

/-- An ordinary rational parameter coincides with a given special parameter
precisely when that special point is a special prenorm of the rational point. -/
theorem ellipticLabel_eq_specialLabel_iff (D : TwistedInnerForm θ L) (A : Frame L)
    (p : EllipticPoint hG θ) (Y : SpecialData D) :
    ellipticLabel D A p = specialLabel A Y ↔ D.SpecialPrenorm p.val Y.point := by
  constructor
  · intro e
    rw [← Y.special.choose_spec.1]
    exact D.specialPrenorm_of_equivalent hG Y.special.choose_spec.2
      (prenormExistence hG θ L D p.val p.property.1).choose_spec
      ((parameter_eq mwAssociation A _ _).mp e.symm)
  · rintro ⟨X, hx, hs, hp⟩
    exact (ellipticLabel_eq D A p X hp).trans (specialLabel_eq_parameter A Y X hx hs).symm

theorem project_eq_cls_iff (hG : IsConnectedReductive G) (C : PairExpansion.Comparisons.{u})
    {P : Set (AdmissiblePair D)} (Y : P) (Z : SpecialData D) :
    PairExpansion.project hG C Y = PairExpansion.cls hG C Z ↔
      specialLabel A Y.val.base = specialLabel A Z := by
  rw [specialLabel_eq_iff]
  exact Quotient.eq

end MW
end Langlands.Stabilization.TwistedElliptic
