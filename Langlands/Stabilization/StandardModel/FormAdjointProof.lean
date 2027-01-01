import Langlands.Stabilization.StandardModel.FormAdjoint

/-! # The adjoint representation of the isometry group -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
open NormedSpace

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

namespace FormAdjoint

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {J : ComplexGL n} {X : Mat n}

private theorem deriv_mul (a b : ℂ → Mat n) (A B : Mat n)
    (ha : ∀ i j, HasDerivAt (fun t => a t i j) (A i j) 0)
    (hb : ∀ i j, HasDerivAt (fun t => b t i j) (B i j) 0) (i j : Fin n) :
    HasDerivAt (fun t => (a t * b t) i j) ((A * b 0 + a 0 * B) i j) 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ => (ha i k).mul (hb k j))

private theorem equation (hg : ClassicalGroup G J) (h : CurveTangent G X) :
    Xᵀ * J.val + J.val * X = 0 := by
  obtain ⟨a, ha, hda⟩ := h
  let b (t : ℂ) := (a t).val.val
  have h0 : b 0 = 1 := by simp [b, ha]
  have hJ (t : ℂ) : (b t)ᵀ * J.val * b t = J.val := hg.1 _ (a t).property
  have hleft := deriv_mul (fun t => (b t)ᵀ) (fun _ => J.val) Xᵀ 0
    (fun i j => hda j i) (fun i j => hasDerivAt_const _ _)
  refine Matrix.ext fun i j => ?_
  have hprod := deriv_mul (fun t => (b t)ᵀ * J.val) b (Xᵀ * J.val + (b 0)ᵀ * 0) X hleft hda i j
  simp only [hJ, h0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_zero, add_zero,
    Matrix.mul_one] at hprod
  exact hprod.unique (hasDerivAt_const _ _)

private theorem exp_cancel (A : Mat n) : exp (-A) * exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel, exp_zero]

private theorem exp_preserves (h : Xᵀ * J.val + J.val * X = 0) (t : ℂ) :
    (exp (t • X))ᵀ * J.val * exp (t • X) = J.val := by
  have ht : (t • X)ᵀ = J.val * (-(t • X)) * (J⁻¹).val := by
    rw [Matrix.transpose_smul, mul_neg, Matrix.mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h,
      Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← Matrix.exp_transpose, ht, Matrix.exp_units_conj, Matrix.mul_assoc _ (J⁻¹).val J.val,
    Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc, exp_cancel, Matrix.mul_one]

/-- The exponential at half the parameter is an isometry, so its determinant squares to one. -/
private theorem exp_special (h : Xᵀ * J.val + J.val * X = 0) (t : ℂ) :
    (exp (t • X)).det = 1 := by
  let A := (t / 2) • X
  have he : t • X = A + A := by
    unfold A
    rw [← add_smul, add_halves]
  rw [he, Matrix.exp_add_of_commute _ _ (Commute.refl _), Matrix.det_mul]
  have hh : (exp A)ᵀ * J.val * exp A = J.val := exp_preserves h _
  have hd := congrArg Matrix.det hh
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  apply mul_right_cancel₀ (Matrix.det_ne_zero_of_left_inverse J.inv_val)
  rw [one_mul, mul_right_comm]
  exact hd

open scoped Matrix.Norms.Operator in
private theorem exp_entries (X : Mat n) (i j : Fin n) :
    HasDerivAt (fun t : ℂ => exp (t • X) i j) (X i j) 0 := by
  let L : Mat n →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have h : HasDerivAt (fun t : ℂ => exp (t • X)) X 0 := by
    simpa using! hasDerivAt_exp_smul_const X (0 : ℂ)
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

private theorem tangent (hg : ClassicalGroup G J) (h : Xᵀ * J.val + J.val * X = 0) :
    CurveTangent G X := by
  let a (t : ℂ) : ComplexGL n := ⟨exp (t • X), exp (-(t • X)),
    by simpa only [neg_neg] using exp_cancel (-(t • X)), exp_cancel _⟩
  let b (t : ℂ) : G := ⟨a t, hg.2 _ (exp_preserves h t) (exp_special h t)⟩
  refine ⟨b, ?_, exp_entries X⟩
  apply Subtype.ext
  apply Units.ext
  change exp ((0 : ℂ) • X) = 1
  simp

private theorem skew {η : ℂ} (hJ : J.valᵀ = (-η) • J.val) (hη : η ^ 2 = 1) (Z : Mat n) :
    (Z * J.val)ᵀ * J.val + J.val * (Z * J.val) = 0 ↔ Zᵀ = η • Z := by
  have he : (Z * J.val)ᵀ * J.val + J.val * (Z * J.val) = J.val * (Z - η • Zᵀ) * J.val := by
    rw [Matrix.transpose_mul, hJ, neg_smul, neg_mul, neg_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, ← Matrix.mul_assoc,
      add_comm, sub_eq_add_neg]
  rw [he]
  rw [sq] at hη
  constructor
  · intro h
    have hz := congrArg (fun X : Mat n => (J⁻¹).val * X * (J⁻¹).val) h
    change (J⁻¹).val * (J.val * (Z - η • Zᵀ) * J.val) * (J⁻¹).val = (J⁻¹).val * 0 * (J⁻¹).val at hz
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at hz
    have hmul := congrArg (η • ·) (sub_eq_zero.mp hz)
    rw [← mul_smul, hη, one_smul] at hmul
    exact hmul.symm
  · intro h
    rw [h, ← mul_smul, hη, one_smul, sub_self, Matrix.mul_zero, Matrix.zero_mul]

private theorem conjugate (g : ComplexGL n) (hg : Preserves J g) (Z : Mat n) :
    g.val * (Z * J.val) * (g⁻¹).val = (g.val * Z * g.valᵀ) * J.val := by
  have he : J.val * (g⁻¹).val = g.valᵀ * J.val := by
    calc
      _ = (g.valᵀ * J.val * g.val) * (g⁻¹).val := congrArg (· * (g⁻¹).val) (Eq.symm hg)
      _ = _ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  simp only [Matrix.mul_assoc, he]

end FormAdjoint

open FormAdjoint

/-- The map `Z ↦ Z * J.val` identifies the transpose eigenspace with the curve tangents
of `G` and intertwines the tensor action of every isometry with conjugation. -/
theorem formAdjoint : FormAdjointStatement := by
  intro n G J η hg hJ hη
  have h (Z : Mat n) : CurveTangent G (Z * J.val) ↔ Zᵀ = η • Z :=
    (Iff.intro (equation hg) (tangent hg)).trans (skew hJ hη Z)
  refine ⟨h, ?_, fun g hpres => conjugate g hpres⟩
  intro X hX
  have hx : X * (J⁻¹).val * J.val = X := by rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  refine ⟨X * (J⁻¹).val, ⟨(h _).mp (hx.symm ▸ hX), hx⟩, ?_⟩
  intro Z hZ
  rw [← hZ.2, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

end Langlands.Stabilization.StandardModel
