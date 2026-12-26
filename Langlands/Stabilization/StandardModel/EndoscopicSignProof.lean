import Langlands.Stabilization.StandardModel.EndoscopicSign

/-! # Reciprocal eigenvalues and the endoscopic sign -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Parameter ParameterImage

universe u v w r f

namespace EndoscopicSign

variable {n : ℕ}

private theorem paired (s J : ComplexGL n) (h : s.val.transpose * J.val * s.val = J.val)
    (D : Spectrum s) : ∃ π : Equiv.Perm (Fin n), ∀ i, D.d i * D.d (π i) = 1 := by
  let K := D.basis.val.transpose * J.val * D.basis.val
  have hn : K.det ≠ 0 := by
    simp only [K, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _)
      (Matrix.GeneralLinearGroup.det_ne_zero _)) (Matrix.GeneralLinearGroup.det_ne_zero _)
  have he : Matrix.diagonal D.d * K * Matrix.diagonal D.d = K := by
    have hy := congrArg (fun M => D.basis.val.transpose * M * D.basis.val) h
    change D.basis.val.transpose * (s.val.transpose * J.val * s.val) * D.basis.val = K at hy
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, D.diagonal,
      Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc _ s.val, D.diagonal] at hy
    simpa only [K, mul_assoc] using hy
  rw [Matrix.det_apply'] at hn
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨π, fun i => ?_⟩
  have hi : K (π i) i ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hπ) i (Finset.mem_univ _)
  have hh := congrArg (fun M : Matrix _ _ ℂ => M (π i) i) he
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
  apply mul_left_cancel₀ hi
  rw [mul_one]
  exact (show K (π i) i * (D.d i * D.d (π i)) = D.d (π i) * K (π i) i * D.d i by ring).trans hh

private theorem product (d : Fin n → ℂ) (π : Equiv.Perm (Fin n)) (h : ∀ i, d i * d (π i) = 1) :
    (∏ i, -d i) = (-1 : ℂ) ^ Fintype.card {i // d i = 1} := by
  let f := fun i => if d i = 1 then (1 : ℂ) else 1 - d i
  have hn : ∏ i, f i ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hi : d i = 1
    · simp [f, hi]
    · simpa only [f, ite_eq_right hi] using sub_ne_zero.mpr (Ne.symm hi)
  have he (i) : -d i * f (π i) = (if d i = 1 then (-1 : ℂ) else 1) * f i := by
    have hh := h i
    by_cases hi : d i = 1
    · rw [hi, one_mul] at hh
      simp [f, hi, hh]
    · have hj : d (π i) ≠ 1 := by
        intro h'
        rw [h', mul_one] at hh
        exact hi hh
      simp only [f, ite_eq_right hi, ite_eq_right hj, one_mul, neg_mul, mul_sub, mul_one, hh]
      ring
  have ha := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp π f,
    ← Finset.prod_filter, Finset.prod_const] at ha
  rw [Fintype.card_subtype]
  exact mul_right_cancel₀ hn ha

private theorem determinant : Determinant := by
  intro n s J h D
  obtain ⟨π, hp⟩ := paired s J h D
  have ht := congrArg Matrix.det D.diagonal
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at ht
  have hd := mul_left_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero D.basis) ht
  rw [Matrix.det_neg, hd, ← Matrix.det_neg, show -Matrix.diagonal D.d = Matrix.diagonal (-D.d) by
    simp [Matrix.diagonal_neg], Matrix.det_diagonal]
  exact product D.d π hp

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {A : ψ.AdjointBasis} {F : Type f} [Field F] [NumberField F]
    (R : RootNumbers A F)

private theorem distinguished (k : R.minus) :
    (A.factor k.val).lam ψ.distinguished = -1 := by
  let j : Fin (A.factor k.val).m := ⟨0, (A.factor k.val).m.pos⟩
  let b : Fin (A.factor k.val).n := ⟨0, (A.factor k.val).n.pos⟩
  have hi : LinearIndependent ℂ (fun a => A.vec k.val (a,j,b)) := by
    apply A.independent.comp (fun a => ⟨k.val, (a,j,b)⟩)
    intro a c h
    simpa using h
  have hν := (Finset.mem_filter.mp k.property).2
  apply Units.ext
  ext a i
  apply Fintype.linearIndependent_iffₛ.mp hi
    (fun u => ((A.factor k.val).lam ψ.distinguished).val u i)
    (fun u => (-1 : ComplexGL (A.factor k.val).l).val u i) ?_ a
  rw [← A.centralizer_action]
  have h := A.parameter_action k.val 1 (-1) i j b
  rw [hν, map_one] at h
  simpa [ParameterImage.distinguished, Matrix.one_apply, ite_mul, mul_ite, ite_smul] using h

private theorem orthogonal (k : R.minus) : ∃ J : ComplexGL (A.factor k.val).l,
    ∀ s, ((A.factor k.val).lam s).val.transpose * J.val * ((A.factor k.val).lam s).val = J.val := by
  obtain ⟨hs, hν⟩ := Finset.mem_filter.mp k.property
  rcases (A.factor k.val).forms (Finset.mem_filter.mp hs).2.1 with h | ⟨_, J, _, h⟩
  · let b : Fin (A.factor k.val).n := ⟨0, (A.factor k.val).n.pos⟩
    have hh := congrArg (fun m : ComplexGL (A.factor k.val).n => m.val b b) (h.1.symm.trans hν)
    norm_num at hh
  · exact ⟨J, h⟩

private theorem atDistinguished (ha : AdjointSignStatement.{u,v,f}) :
    R.value ψ.distinguished = (-1 : ℂ) ^ Fintype.card (Coordinates R) := by
  rw [(ha R).2.1, ← Finset.prod_attach, Fintype.card_sigma, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [distinguished R k]
  simp [Matrix.det_neg]

private theorem atTranslate (ha : AdjointSignStatement.{u,v,f}) (s : ψ.centralizer)
    (e : ∀ k : R.minus, Spectrum ((A.factor k.val).lam s)) :
    R.value (ψ.distinguished * s) =
      (-1 : ℂ) ^ Fintype.card (Σ k : R.minus, {i // (e k).d i = 1}) := by
  rw [(ha R).2.1, ← Finset.prod_attach, Fintype.card_sigma, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨J, hJ⟩ := orthogonal R k
  rw [map_mul, distinguished R k, neg_one_mul]
  exact determinant _ J (hJ s) (e k)

end EndoscopicSign

open EndoscopicSign

theorem endoscopicSign : EndoscopicSignStatement.{u,v,w,r,f} := by
  refine ⟨determinant, ?_⟩
  intro ha ha' F _ _ W _ L P _ ψ A R W' _ L' P' _ ψ' A' R' s D
  have h : R'.value ψ'.distinguished = R.value (ψ.distinguished * s) := by
    rw [atDistinguished R' ha', atTranslate R ha s D.spectrum, Fintype.card_congr D.fixed]
  rw [← (ha' R').1.exists.choose_spec, ← (ha R).1.exists.choose_spec, map_mul] at h
  exact Units.ext (Int.cast_injective (α := ℂ) h)

end Langlands.Stabilization.StandardModel
