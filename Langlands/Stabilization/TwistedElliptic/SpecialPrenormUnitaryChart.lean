import Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Stabilization.TwistedElliptic.InnerFormPinning

/-! # Pinned chart and cochain for the real degree-four forms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

open GroupScheme Endoscopy Centralizer InnerFormCochain
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "K" => AlgebraicClosure ℝ
local notation "Mat" => Matrix (Fin 4) (Fin 4) K

variable {G H : GroupScheme (Spec (CommRingCat.of ℝ))}

/-- Construct the pinned chart while retaining the input cochain in source coordinates. -/
private theorem pinned (hH : IsQuasiSplit H) (θ : G ≅ G)
    (e : overClosure G ≅ overClosure H) (u : Gal ℝ → Geom H) (hu_cont : IsLocallyConstant u)
    (hu : ∀ σ g, geomIso e (σ • g) = u σ * (σ • geomIso e g) * (u σ)⁻¹) :
    ∃ (L : QuasiSplitChart ℝ) (D : TwistedInnerForm θ L),
      ∀ σ, (geomIso D.groupIso).symm (D.u σ) = (geomIso e).symm (u σ) := by
  have hR := hH.isConnectedReductive
  have : IsAffineHom H.X.hom := hR.isAffineHom
  obtain ⟨ψ, r, d, i, hi, hc⟩ := exists_pinnedTwist hH θ e u hu
  have hc' := geomIso_compatible e r hc
  have hΘ : ∀ (σ : Gal ℝ) g, σ • geomAut θ g = geomAut θ (σ • g) :=
    InnerFormTransport.smul_geomAut θ
  have hP : ∀ (σ : Gal ℝ) b, σ • geomAut ψ b = geomAut ψ (σ • b) :=
    InnerFormTransport.smul_geomAut ψ
  have hzc := zeta_commute (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc'
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Smooth H.X.hom := hR.smooth
  have hz_cont : IsLocallyConstant (zeta (geomAut ψ) u r) := by
    have h1 : IsLocallyConstant (fun σ : Gal ℝ => u σ * (σ • r)) :=
      hu_cont.comp₂ (isLocallyConstant_smul r) (· * ·)
    have h2 := hu_cont.comp (fun x => (geomAut ψ x)⁻¹)
    exact (h1.comp₂ h2 (· * ·)).comp₂ (IsLocallyConstant.const r⁻¹) (· * ·)
  let L : QuasiSplitChart ℝ := ⟨H, hH, ψ, d, i, hi⟩
  let D : TwistedInnerForm θ L := {
    groupIso := e
    origin := r
    compatible := hc
    u := u
    z := zeta (geomAut ψ) u r
    u_cont := hu_cont
    z_cont := hz_cont
    z_central := fun σ => isCentralPoint_of_commute hR (hzc σ)
    defect_central := fun σ τ => isCentralPoint_of_commute hR
      (defect_commute (geomIso e) u hu σ τ)
    defect_eq := fun σ τ =>
      zeta_defect (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc' σ τ
    group_descent := hu
    space_descent := fun σ p =>
      zeta_descent (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc' σ p }
  exact ⟨L, D, fun _ => rfl⟩

def P : Mat := diagonal ![1, 1, 1, -1]

def J : Mat := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]

private def R (a : K) : Mat :=
  !![0, 0, 0, -a; 0, 0, a, 0; 0, -a, 0, 0; -a, 0, 0, 0]

private theorem det_R (a : K) (ha : a ^ 4 = -1) : (R a).det = 1 := by
  have h : (R a).det = -(a ^ 4) := by
    simp [R, det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
    ring
  rw [h, ha, neg_neg]

theorem J_mul_neg : J * -J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem R_mul_J (a : K) : R a * J = a • P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, J, R, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The two unitary actions differ by conjugation by the determinant-one lift of `P J⁻¹`. -/
private theorem intertwine (a : K) (X Y Z V A : Mat) (hz : Z * Y = 1) (hv : R a * V = 1)
    (hx : X * P * A = P) (hy : Y * J * A = J) : X = R a * Y * V := by
  have hA : J * A = Z * J := by
    simpa only [← mul_assoc, hz, one_mul] using congrArg (fun W : Mat => Z * W) hy
  have h : X * R a * Z * J = R a * J := by
    calc
      _ = X * ((R a * J) * A) := by simp only [mul_assoc, hA]
      _ = _ := by rw [R_mul_J, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc, hx]
  have he : X * R a * Z = R a := by
    have he := congrArg (fun W : Mat => W * -J) h
    simpa only [mul_assoc, J_mul_neg, mul_one] using he
  have he' := congrArg (fun W : Mat => W * Y) he
  simp only [mul_assoc, hz, mul_one] at he'
  rw [← he', mul_assoc, hv, mul_one]

/-- Convert the two matrix descriptions of real structures into the pinned
inner twist, retaining the prescribed matrix at complex conjugation. -/
theorem of_forms (hG : IsConnectedReductive G) (hH : IsQuasiSplit H)
    (θ : G ≅ G) (hθ : IsQuasiSemisimple θ 1) (e : overClosure G ≅ overClosure H)
    (σ : Gal ℝ) (hσ : σ * σ = 1) (hne : σ ≠ 1) (hall : ∀ τ : Gal ℝ, τ = 1 ∨ τ = σ)
    (a : K) (ha : a ^ 4 = -1) (hbar : σ a * a = 1)
    (ρ : Geom G →* Mat) (hinj : Function.Injective ρ) (hdet : ∀ t, (ρ t).det = 1)
    (hsur : ∀ X : Mat, X.det = 1 → ∃ t, ρ t = X)
    (hP : ∀ t, ρ (σ • t) * P * ((ρ t).map σ)ᵀ = P)
    (hJ : ∀ t, ρ ((geomIso e).symm (σ • geomIso e t)) * J * ((ρ t).map σ)ᵀ = J)
    (hfix : ∀ t, t ∈ geomFull hG θ 1 ↔ ρ t * P * (ρ t)ᵀ = P) :
    SpecialPrenormRealizationStatement := by
  classical
  have : Finite (Gal ℝ) := Finite.of_surjective (fun b : Bool => if b then σ else 1) (by
    intro τ
    rcases hall τ with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩)
  obtain ⟨r, hr⟩ := hsur _ (det_R a ha)
  let u : Gal ℝ → Geom H := fun τ => if τ = 1 then 1 else geomIso e r
  have hu (τ : Gal ℝ) (t : Geom G) :
      geomIso e (τ • t) = u τ * (τ • geomIso e t) * (u τ)⁻¹ := by
    rcases hall τ with h | h
    · simp [h, u]
    rw [h, show u σ = geomIso e r from ite_eq_right hne]
    apply (geomIso e).symm.injective
    rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    let y := (geomIso e).symm (σ • geomIso e t)
    apply hinj
    rw [map_mul, map_mul, hr]
    exact intertwine a _ (ρ y) (ρ y⁻¹) (ρ r⁻¹) _
      (by rw [← map_mul, inv_mul_cancel, map_one])
      (by rw [← hr, ← map_mul, mul_inv_cancel, map_one]) (hP t) (hJ t)
  obtain ⟨L, D, he⟩ := pinned hH θ e u (IsLocallyConstant.of_discrete _) hu
  refine ⟨G, hG, θ, L, D, σ, ρ, a, hθ, hσ, ha, hbar, hinj, hdet, hsur, hP, ?_, hfix⟩
  rw [he, show u σ = geomIso e r from ite_eq_right hne, MulEquiv.symm_apply_apply]
  exact hr

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
