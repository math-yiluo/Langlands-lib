import Langlands.Stabilization.TwistedElliptic.PreservedTori
import Langlands.Stabilization.TwistedElliptic.PrenormTransport

/-! # Equivalence of prenorms and stable conjugacy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer PrenormTransport

universe u

namespace LPair

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : QuasiSplitChart F} {θ : G ≅ G} (D : TwistedInnerForm θ L)

/-- A composite transporter has error equal to the conjugated second error
times the first error. -/
theorem equivalent_equivalence : Equivalence (Equivalent (D := D)) := by
  constructor
  · intro A
    refine ⟨1, ?_, fun σ => ?_⟩
    · rw [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]
    · simp
  · rintro A B ⟨y, hy, ha⟩
    refine ⟨y⁻¹, ?_, fun σ => ?_⟩
    · rw [← hy, ← TwistedSpace.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one,
        TwistedSpace.one_left, TwistedSpace.right_one]
    · rw [← hy, I_conj]
      have he : y * (y⁻¹ * A.a σ * (σ • y⁻¹)⁻¹ * (B.a σ)⁻¹) * y⁻¹ =
          (y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹)⁻¹ := by
        rw [smul_inv']
        group
      rw [he]
      exact (L.I A.point).inv_mem (ha σ)
  · rintro A B C ⟨y, hy, ha⟩ ⟨w, hw, hb⟩
    refine ⟨y * w, ?_, fun σ => ?_⟩
    · rw [TwistedSpace.conj_mul, hy, hw]
    · have h := hb σ
      rw [← hy, I_conj] at h
      have he : y * w * C.a σ * (σ • (y * w))⁻¹ * (A.a σ)⁻¹ =
          y * (w * C.a σ * (σ • w)⁻¹ * (B.a σ)⁻¹) * y⁻¹ *
            (y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹) := by
        rw [smul_mul']
        group
      rw [he]
      exact (L.I A.point).mul_mem h (ha σ)

variable (x x' : Geom L.group) (p r : rationalPoints G) (s : Geom G)

omit [CharZero F] in
private theorem point_test :
    endpoint θ p s = geometricPoint r ↔
      (geomChart L.twist).conj (x * geomIso D.groupIso s * x'⁻¹)
        (D.translate x (geometricPoint p)) = D.translate x' (geometricPoint r) := by
  have hi : Function.Injective ((geomChart L.twist).conj x'⁻¹) := by
    intro a b h
    change (x'⁻¹)⁻¹ * a * geomAut L.twist x'⁻¹ =
      (x'⁻¹)⁻¹ * b * geomAut L.twist x'⁻¹ at h
    exact mul_left_cancel (mul_right_cancel h)
  rw [TwistedInnerForm.translate, TwistedInnerForm.translate, ← TwistedSpace.conj_mul,
    ← mul_assoc, inv_mul_cancel_left, TwistedSpace.conj_mul, hi.eq_iff, ← phi_endpoint,
    (phi_injective D).eq_iff]

omit [CharZero F] in
private theorem error_eq (σ : Gal F) :
    let y := x * geomIso D.groupIso s * x'⁻¹
    y * D.translatedCochain x' σ * (σ • y)⁻¹ * (D.translatedCochain x σ)⁻¹ =
      x * geomIso D.groupIso (TwistedConjugacy.boundary (Gal F) s σ) * x⁻¹ := by
  dsimp only [TwistedInnerForm.translatedCochain, TwistedConjugacy.boundary]
  rw [map_mul, map_inv, D.group_descent, smul_mul', smul_mul', smul_inv']
  group

private theorem error_test (hG : IsConnectedReductive G) :
    let y := x * geomIso D.groupIso s * x'⁻¹
    IsStableTransporter hG θ p s ↔
      ∀ σ : Gal F, y * D.translatedCochain x' σ * (σ • y)⁻¹ * (D.translatedCochain x σ)⁻¹ ∈
        L.I (D.translate x (geometricPoint p)) := by
  apply forall_congr'
  intro σ
  rw [error_eq, TwistedInnerForm.translate, I_conj, I_phi, inv_inv, ← mul_assoc,
    inv_mul_cancel_left, inv_mul_cancel_right]

/-- Compare the two conditions for a fixed transporter, then change variables
bijectively in the existential quantifier. -/
theorem stable_iff_equivalent (hG : IsConnectedReductive G) (A B : LPair D)
    (hA : A.IsPrenorm p) (hB : B.IsPrenorm r) :
    StablyConjugate hG θ p r ↔ A.Equivalent B := by
  obtain ⟨a, ha, ha'⟩ := hA
  obtain ⟨b, hb, hb'⟩ := hB
  unfold StablyConjugate Equivalent
  rw [← ha, ← hb, ← ha', ← hb']
  constructor
  · rintro ⟨t, ht, ht'⟩
    exact ⟨_, (point_test D a b p r t).mp ht, (error_test D a b p t hG).mp ht'⟩
  · rintro ⟨y, hy, hy'⟩
    let t := (geomIso D.groupIso).symm (a⁻¹ * y * b)
    have he : a * geomIso D.groupIso t * b⁻¹ = y := by
      unfold t
      rw [MulEquiv.apply_symm_apply]
      group
    refine ⟨t, (point_test D a b p r t).mpr ?_, (error_test D a b p t hG).mpr ?_⟩
    · rwa [he]
    · rwa [he]

end LPair

/-- Independence of the auxiliary group and the stable conjugacy test for prenorms. -/
theorem prenorm : PrenormStatement.{u} := by
  intro F _ _ L
  refine ⟨L.J_eq, ?_⟩
  intro G hG θ D
  exact ⟨LPair.equivalent_equivalence D, fun p r => LPair.stable_iff_equivalent D p r hG⟩

end Langlands.Stabilization.TwistedElliptic
