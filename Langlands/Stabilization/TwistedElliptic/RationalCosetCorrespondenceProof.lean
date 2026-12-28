import Langlands.Stabilization.TwistedElliptic.GeometricQuotientLift
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof

/-! # Descent of the rational coset correspondence -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Adelic Enlargement Centralizer AdelicPair
universe u
namespace CosetChart

set_option backward.isDefEq.respectTransparency false
variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {w : Geom L.group} {x : WidePoints P.H}

theorem ratio_mem (hI : ∀ b ∈ L.centerJ q, (geomChart L.twist).conj b q = q → b ∈ L.I q)
    (hx : P.Admissible D x) (hw : P.Admissible D (P.constantPoint w)) (σ : Gal F) :
    (P.discrepancy D (P.constantPoint w) σ)⁻¹ * P.discrepancy D x σ ∈
      (wideMap P.i).range := by
  obtain ⟨a, _, ha, haJ, hxa⟩ := hx
  obtain ⟨b, _, hb, hbJ, hwb⟩ := hw
  let C := geomChart L.twist
  have he : C.conj (a σ) q = C.conj (b σ) q :=
    mul_left_cancel ((ha σ).symm.trans (hb σ))
  have hfix : C.conj (a σ * (b σ)⁻¹) q = q := by
    rw [C.conj_mul, he, ← C.conj_mul, mul_inv_cancel]
    exact (C.centralizer q).one_mem
  have hc := hI _ ((L.centerJ q).mul_mem (haJ σ) ((L.centerJ q).inv_mem (hbJ σ))) hfix
  have hcomm := (hbJ σ).2 _ (haJ σ).1
  have hcomm' : Commute (b σ) (a σ) := hcomm.symm
  rw [← hcomm'.inv_left.eq] at hc
  obtain ⟨y, hy⟩ := P.exists_widePoint_of_mem_I hc
  have hm : P.constantPoint ((b σ)⁻¹ * a σ) ∈ (wideMap P.i).range := ⟨y, hy⟩
  have h := (wideMap P.i).range.mul_mem
    ((wideMap P.i).range.mul_mem ((wideMap P.i).range.inv_mem (hwb σ)) hm) (hxa σ)
  rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel_left] at h
  exact h

theorem admissible_of_ratio (hw : P.Admissible D (P.constantPoint w))
    (hm : ∀ σ, (P.discrepancy D (P.constantPoint w) σ)⁻¹ * P.discrepancy D x σ ∈
      (wideMap P.i).range) : P.Admissible D x := by
  obtain ⟨b, hb, hd, hJ, h⟩ := hw
  refine ⟨b, hb, hd, hJ, fun σ => ?_⟩
  have hv := (wideMap P.i).range.mul_mem (h σ) (hm σ)
  rwa [mul_assoc, mul_inv_cancel_left] at hv

theorem admissible_base (P : Enlargement M R) (h : SpecialCentreStatement.{u})
    (hA : ∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) :
    P.Admissible D (P.constantPoint w) := by
  obtain ⟨A, rfl, hsp, he⟩ := hA
  obtain ⟨hIJ, hf, hcen, _⟩ := h L A.point A.quasiSemisimple
  obtain ⟨b, c, hb, _, hbJ, hcI, hbc⟩ := A.exists_centre_factor hsp hIJ hcen
  refine ⟨b, hb, fun σ => ?_, hbJ, fun σ => ?_⟩
  · have hd := A.descent σ
    rw [hbc σ, (QuasiSplitChart.commute_I_of_centerJ (hbJ σ) (hcI σ)).eq,
      (geomChart L.twist).conj_mul, hf _ (hcI σ)] at hd
    exact hd
  · obtain ⟨y, hy⟩ := P.exists_widePoint_of_mem_I (hcI σ)
    rw [RationalGeometric.discrepancy, he, hbc, map_mul, inv_mul_cancel_left]
    exact ⟨y, hy⟩

end CosetChart

open CosetChart

theorem rationalCosetCorrespondence_of_centre (h : SpecialCentreStatement.{u}) :
    RationalCosetCorrespondenceStatement.{u} := by
  intro F _ _ G hG θ L D q M R P _ p w _ hw hA
  obtain ⟨Q, r, hr⟩ := presentation hG (stableCentralizer hG θ p).1 inferInstance
  obtain ⟨Y, s, hs, hl⟩ := presentation_lift P.reductive P.connected P.closedI
  have ha := admissible_base P h hA
  refine ⟨fun c => ?_, fun _ _ x' hc => corresponds_iff_mk hs x' hc, fun x hx => ?_,
    fun _ _ _ hc hc' => coset_unique hr hc hc'⟩
  · obtain ⟨t, ht⟩ := hr.exists_value c
    obtain ⟨x, hm⟩ := match_of_value hr hs hw hl (scalarExtension F ≫ t)
    have hc := (match_iff ht).mp hm
    exact ⟨x, admissible_of_ratio ha (discrepancy_mem hG hc), hc⟩
  · obtain ⟨d, hd⟩ := match_of_point hr hs hw x
    obtain ⟨A, rfl, _, _⟩ := hA
    have hI := (h L _ A.quasiSemisimple).2.2.2
    obtain ⟨t, rfl⟩ := exists_adelicPoint_of_fixed d
      (fixed_of_match hG hd (ratio_mem hI hx ha))
    obtain ⟨c, ht⟩ := hr.exists_coset t
    exact ⟨c, (match_iff ht).mp hd⟩

/-- Rational adelic cosets correspond to admissible geometric adelic cosets
under the translated chart of a rational prenorm. -/
theorem rationalCosetCorrespondence : RationalCosetCorrespondenceStatement.{u} :=
  rationalCosetCorrespondence_of_centre specialCentre

end Langlands.Stabilization.TwistedElliptic
