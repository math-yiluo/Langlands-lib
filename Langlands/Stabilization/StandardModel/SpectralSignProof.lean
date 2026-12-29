import Langlands.Stabilization.StandardModel.SpectralSign

/-! # The determinant of the action on opposite weights -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Parameter ParameterImage

universe u v f

namespace SpectralSign

variable {m : ℕ}

private def exchange (S : Finset (Fin m)) : Equiv.Perm (Fin m ⊕ Fin m) :=
  let f : Fin m ⊕ Fin m → Fin m ⊕ Fin m
    | .inl j => if j ∈ S then .inr j else .inl j
    | .inr j => if j ∈ S then .inl j else .inr j
  have hf : Function.Involutive f := by
    rintro (j | j) <;> by_cases h : j ∈ S <;> simp [f, h]
  ⟨f, f, hf, hf⟩

private theorem exchange_sign (S : Finset (Fin m)) :
    Equiv.Perm.sign (exchange S) = (-1 : ℤˣ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have he : exchange (∅ : Finset (Fin m)) = 1 := by
      ext (j | j) <;> simp [exchange]
    simp [he]
  | @insert i S hi ih =>
    have he : exchange (insert i S) = exchange S * Equiv.swap (.inl i) (.inr i) := by
      ext (j | j) <;> by_cases h : j = i
      · subst j
        simp [exchange, hi]
      · simp [exchange, Equiv.swap_apply_def, h]
      · subst j
        simp [exchange, hi]
      · simp [exchange, Equiv.swap_apply_def, h]
    rw [he, map_mul, Equiv.Perm.sign_swap (by simp), ih, Finset.card_insert_of_notMem hi, pow_succ]

private theorem exchange_pairing (S : Finset (Fin m)) :
    (pairing m).submatrix (exchange S) (exchange S) = pairing m := by
  ext (i | i) (j | j) <;> by_cases h : i = j
  all_goals try subst j
  all_goals by_cases hi : i ∈ S
  all_goals simp [pairing, exchange, hi, Matrix.one_apply]
  all_goals by_cases hj : j ∈ S <;> simp [hj, h]

private theorem triangular (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (hx : X.transpose * pairing m * X = pairing m) (hz : X.toBlocks₂₁ = 0) : X.det = 1 := by
  have h : Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ 0 X.toBlocks₂₂ = X := by
    rw [← hz, Matrix.fromBlocks_toBlocks]
  have hv := congrArg Matrix.toBlocks₁₂ hx
  rw [← h] at hv
  simp only [pairing, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₂, zero_mul, mul_zero, mul_one, zero_add, add_zero] at hv
  have hd := congrArg Matrix.det hv
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  rw [← h, Matrix.det_fromBlocks_zero₂₁]
  exact hd

private theorem determinant : Determinant := by
  intro m S T h
  let e := exchange S
  let X := T.submatrix id e
  have hX : X.transpose * pairing m * X = pairing m := by
    have ha : X.transpose * pairing m = (T.transpose * pairing m).submatrix e id := by
      simpa only [X, Matrix.transpose_submatrix, Equiv.coe_refl, Matrix.submatrix_id_id] using
        Matrix.submatrix_mul_equiv T.transpose (pairing m) e (Equiv.refl _) id
    rw [ha]
    have hb := Matrix.submatrix_mul_equiv (T.transpose * pairing m) T e (Equiv.refl _) e
    rw [h.preserves, exchange_pairing] at hb
    exact hb
  have hz : X.toBlocks₂₁ = 0 := by
    ext i j
    change T (.inr i) (exchange S (.inl j)) = 0
    by_cases hj : j ∈ S
    · simpa [exchange, hj] using h.negative i j hj
    · simpa [exchange, hj] using h.positive i j hj
  have hd := triangular X hX hz
  have he : T = X.submatrix id e := by
    ext i j
    exact congrArg (T i) (e.left_inv j).symm
  rw [he, Matrix.det_permute', hd, mul_one, exchange_sign]
  simp

variable {ι : Type} [Fintype ι] {Φ : Finset (ι → ℤ)} {w : Matrix ι ι ℤ}

private theorem splitting {l : ℕ} {g : ComplexGL l} (D : Splitting Φ w g) :
    g.val.det = D.levi.det * (-1 : ℂ) ^
      (Finset.univ.filter fun i => D.weight i ∈ inversions Φ w).card := by
  have h := congrArg Matrix.det D.decomposition
  rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁, determinant _ _ D.action, mul_comm] at h
  exact mul_left_cancel₀ D.nonsingular h

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {A : ψ.AdjointBasis} {F : Type f} [Field F] [NumberField F]
    {R : RootNumbers A F} {s : ψ.centralizer} (D : Family R s Φ w)

private theorem ambient (ha : AdjointSignStatement.{u,v,f}) :
    R.value s = leviSign D * ∏ α ∈ inversions Φ w, (-1 : ℂ) ^ mult D α := by
  rw [(ha R).2.1, ← Finset.prod_attach]
  trans ∏ k : R.minus, (D k).levi.det * (-1 : ℂ) ^
    (Finset.univ.filter fun i => (D k).weight i ∈ inversions Φ w).card
  · exact Finset.prod_congr rfl fun k _ => splitting (D k)
  rw [Finset.prod_mul_distrib, leviSign, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  unfold mult
  rw [Finset.sum_comm (s := inversions Φ w)]
  simp_rw [Finset.sum_card_fiberwise_eq_card_filter]

end SpectralSign

open SpectralSign

theorem spectralSign : SpectralSignStatement.{u,v,f} := by
  refine ⟨determinant, ?_⟩
  intro ha F _ _ W _ L P _ ψ A R s ι _ Φ Ψ w D r hr
  rw [hr, (ha R).1.exists.choose_spec, ambient D ha]
  ring

end Langlands.Stabilization.StandardModel
