import Langlands.TraceFormula.Local.ConstantTerm.Basic
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Analysis.Local.AutomorphismHaarModulusContinuity

/-! # Continuity and conjugation invariance of the modulus `δ_P` -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory MeasureTheory.Measure Langlands.Endoscopy

universe u v w z

section Twisted

variable {G : Type*} [Group G] {X : Type*} (B : TwistedSpace G X)

/-- The defining relation `ad(δ)(g) δ = δ g` of the twisted adjoint automorphism. -/
theorem left_ad (δ : X) (g : G) : B.left (B.ad δ g) δ = B.right δ g :=
  (B.right_eq_left_ad δ g).symm

/-- `ad(x δ)(g) = x ad(δ)(g) x⁻¹`. -/
theorem ad_left (x : G) (δ : X) (g : G) : B.ad (B.left x δ) g = x * B.ad δ g * x⁻¹ := by
  rw [B.ad_left, MulEquiv.trans_apply, MulAut.conj_apply]

/-- `ad(δ x)(g) = ad(δ)(x g x⁻¹)`. -/
theorem ad_right (δ : X) (x g : G) : B.ad (B.right δ x) g = B.ad δ (x * g * x⁻¹) := by
  rw [← left_ad, ad_left, map_mul, map_mul, map_inv]

end Twisted

namespace LeviChart

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  (P : LeviChart B C)

omit [IsTopologicalGroup G] in
theorem inv_conj_mem (m : M) (u : G) (hu : u ∈ P.U) : (P.i m)⁻¹ * u * P.i m ∈ P.U := by
  simpa [map_inv] using P.normal m⁻¹ u hu

/-- Conjugation `u ↦ i(m) u i(m)⁻¹` on `U`. -/
def AdU (m : M) : P.U ≃ₜ* P.U where
  toFun u := ⟨P.i m * u.val * (P.i m)⁻¹, P.normal m u.val u.2⟩
  invFun u := ⟨(P.i m)⁻¹ * u.val * P.i m, P.inv_conj_mem m u.val u.2⟩
  left_inv u := Subtype.ext (by simp [mul_assoc])
  right_inv u := Subtype.ext (by simp [mul_assoc])
  map_mul' u v := Subtype.ext (by simp [mul_assoc])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

@[simp] theorem AdU_apply (m : M) (u : P.U) : (P.AdU m u : G) = P.i m * u.val * (P.i m)⁻¹ :=
  rfl

@[simp] theorem AdU_symm_apply (m : M) (u : P.U) :
    ((P.AdU m).symm u : G) = (P.i m)⁻¹ * u.val * P.i m :=
  rfl

@[simp] theorem adU_symm_apply (y : Y) (u : P.U) :
    ((P.adU y).symm u : G) = (B.ad (P.j y)).symm u.val :=
  rfl

theorem adU_left (m : M) (y : Y) (u : P.U) : P.adU (C.left m y) u = P.AdU m (P.adU y u) := by
  apply Subtype.ext
  simp only [adU_apply, AdU_apply]
  rw [P.left, ad_left]

theorem adU_conj (m : M) (y : Y) (u : P.U) :
    P.adU (C.conj m y) u = (P.AdU m).symm (P.adU y (P.AdU m u)) := by
  apply Subtype.ext
  simp only [adU_apply, AdU_symm_apply, AdU_apply, TwistedSpace.conj]
  rw [P.right, P.left, ad_right, ad_left, map_inv, inv_inv]

/-- `δ_P` is invariant under conjugation by `M`. -/
theorem modulus_conj [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [MeasurableSpace M] (m : M) (y : Y) : P.modulus (C.conj m y) = P.modulus y := by
  have h : P.adU (C.conj m y) = (P.AdU m).trans ((P.adU y).trans (P.AdU m).symm) :=
    ContinuousMulEquiv.ext fun u => P.adU_conj m y u
  have hpos := mulEquivHaarChar_pos (P.AdU m)
  simp only [modulus, h, mulEquivHaarChar_trans, mulEquivHaarChar_symm]
  rw [mul_comm (mulEquivHaarChar (P.adU y)), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- `δ_P` is continuous. -/
theorem continuous_modulus [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [T2Space G] [MeasurableSpace M] [IsTopologicalGroup M] [LocallyCompactSpace Y] :
    Continuous (fun y => (P.modulus y : ℝ)) := by
  obtain ⟨y₀⟩ := C.nonempty
  let e := (C.chartHomeomorph P.leviTopological y₀).symm
  have h : P.adU = fun y => (P.adU y₀).trans (P.AdU (e y)) := by
    funext y
    have hy : C.left (e y) y₀ = y :=
      (C.chartHomeomorph P.leviTopological y₀).apply_symm_apply y
    refine ContinuousMulEquiv.ext fun u => ?_
    have hu := P.adU_left (e y) y₀ u
    rw [hy] at hu
    exact hu
  have hi : Continuous (fun p : Y × P.U => P.i (e p.1)) :=
    P.i.continuous.comp (e.continuous.comp continuous_fst)
  refine Langlands.Haar.automorphismHaarModulusContinuity (X := Y) (G := P.U) P.adU haar ?_ ?_
  · rw [h]
    change Continuous (fun p : Y × P.U => P.AdU (e p.1) (P.adU y₀ p.2))
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    exact (hi.mul (continuous_subtype_val.comp
      ((P.adU y₀).continuous.comp continuous_snd))).mul hi.inv
  · rw [h]
    have hinv : Continuous (fun p : Y × P.U => (P.AdU (e p.1)).symm p.2) := by
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      exact (hi.inv.mul (continuous_subtype_val.comp continuous_snd)).mul hi
    exact (P.adU y₀).symm.continuous.comp hinv

end LeviChart

/-- Proof of `ModulusStatement`. -/
theorem modulusStatement : ModulusStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ M _ _ _ _ Y _ _ B C P
  exact ⟨P.continuous_modulus, P.modulus_conj⟩

end Langlands.TraceFormula.Local.ConstantTerm
