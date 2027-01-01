import Langlands.Stabilization.StandardModel.UnitaryAdjoint

/-! # The adjoint representation of the unitary dual group -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
open NormedSpace

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Endoscopy.Data.Doubling Shimura.KottwitzDual
open UnitaryExtension (theta)

namespace UnitaryAdjoint

variable {n : ℕ}

private theorem sign_sq (n : ℕ) : sign n * sign n = 1 := by
  rw [sign, neg_mul_neg, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem form_transpose (n : ℕ) : (form n).valᵀ = (-sign n) • (form n).val := by
  change (signedAntidiagonal n ℂ)ᵀᵀ = _ • (signedAntidiagonal n ℂ)ᵀ
  rw [Matrix.transpose_transpose, sign, neg_neg, Matrix.smul_eq_diagonal_mul,
    ← Matrix.scalar_apply, ← signedAntidiagonal_mul_self, Matrix.mul_assoc,
    signedAntidiagonal_mul_transpose, Matrix.mul_one]

private theorem theta_val (g : ComplexGL n) :
    (theta n g).val = ((form n)⁻¹).val * (g⁻¹).valᵀ * (form n).val := by
  rw [UnitaryExtension.theta, Endoscopy.glTwist_one]
  rfl

private theorem form_inv (g : ComplexGL n) :
    (form n).val * (g⁻¹).val = (theta n g).valᵀ * (form n).val := by
  have hh : theta n (theta n g) = g := Endoscopy.glTwist_glTwist _ _ _ _
  have ht := theta_val ((theta n g)⁻¹)
  rw [map_inv, hh, inv_inv (theta n g)] at ht
  rw [ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

private theorem preserves (g : ComplexGL n) :
    g.valᵀ * (form n).val * (theta n g).val = (form n).val := by
  have hh : theta n (theta n g) = g := Endoscopy.glTwist_glTwist _ _ _ _
  have h := form_inv (theta n g)
  rw [hh] at h
  rw [← h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

private theorem conjugate (g : ComplexGL n) (Z : Mat n) :
    (rho n g).val * tensor Z * ((rho n g)⁻¹).val =
      tensor (g.val * Z * (theta n g).valᵀ) := by
  have hh : theta n (theta n g) = g := Endoscopy.glTwist_glTwist _ _ _ _
  change blocks g.val 0 0 (theta n g).val * tensor Z *
    blocks (g⁻¹).val 0 0 ((theta n g)⁻¹).val = _
  simp only [tensor, blocks_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, form_inv, hh, smul_zero]

private theorem exchange (Z : Mat n) :
    (swap n).val * tensor Z * ((swap n)⁻¹).val = tensor (sign n • Zᵀ) := by
  simp [swap, tensor, blocks_mul, Matrix.transpose_smul, ← mul_smul, sign_sq]

private theorem deriv_mul (a b : ℂ → Mat n) (A B : Mat n)
    (ha : ∀ i j, HasDerivAt (fun t => a t i j) (A i j) 0)
    (hb : ∀ i j, HasDerivAt (fun t => b t i j) (B i j) 0) (i j : Fin n) :
    HasDerivAt (fun t => (a t * b t) i j) ((A * b 0 + a 0 * B) i j) 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ => (ha i k).mul (hb k j))

private theorem exp_cancel (A : Mat n) : exp (-A) * exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel, exp_zero]

open scoped Matrix.Norms.Operator in
private theorem exp_entries (X : Mat n) (i j : Fin n) :
    HasDerivAt (fun t : ℂ => exp (t • X) i j) (X i j) 0 := by
  let L : Mat n →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have h : HasDerivAt (fun t : ℂ => exp (t • X)) X 0 := by
    simpa using! hasDerivAt_exp_smul_const X (0 : ℂ)
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

private theorem deriv_blocks {a b : ℂ → Mat n} {A B : Mat n}
    (ha : ∀ i j, HasDerivAt (fun t => a t i j) (A i j) 0)
    (hb : ∀ i j, HasDerivAt (fun t => b t i j) (B i j) 0) (i j : Fin (n+n)) :
    HasDerivAt (fun t => blocks (a t) 0 0 (b t) i j) (blocks A 0 0 B i j) 0 := by
  change HasDerivAt (fun t => Matrix.fromBlocks (a t) 0 0 (b t)
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
    (Matrix.fromBlocks A 0 0 B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) 0
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
  · exact ha _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hb _ _

private theorem deriv_theta {g : ℂ → ComplexGL n} (hg : g 0 = 1) {Z Y : Mat n}
    (ha : ∀ i j, HasDerivAt (fun t => (g t).val i j) ((Z * (form n).val) i j) 0)
    (hb : ∀ i j, HasDerivAt (fun t => (theta n (g t)).val i j) (Y i j) 0) :
    Y = (sign n • Zᵀ) * (form n).val := by
  let J := form n
  have hleft := deriv_mul (fun t => (g t).valᵀ) (fun _ => J.val) (Z * J.val)ᵀ 0
    (fun i j => ha j i) (fun i j => hasDerivAt_const _ _)
  have he : (Z * J.val)ᵀ * J.val + J.val * Y = 0 := by
    refine Matrix.ext fun i j => ?_
    have hprod := deriv_mul (fun t => (g t).valᵀ * J.val) (fun t => (theta n (g t)).val)
      ((Z * J.val)ᵀ * J.val + (g 0).valᵀ * 0) Y hleft hb i j
    simp only [J, preserves, hg, map_one, Units.val_one, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_one] at hprod
    exact hprod.unique (hasDerivAt_const _ _)
  have he' := eq_neg_of_add_eq_zero_right he
  unfold J at he'
  rw [Matrix.transpose_mul, form_transpose, neg_smul, neg_mul, neg_mul, neg_neg,
    Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_assoc] at he'
  have hf := congrArg (fun W => ((form n)⁻¹).val * W) he'
  simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using hf

private theorem tensor_injective : Function.Injective (tensor (n := n)) := by
  intro X Y h
  rw [tensor, tensor, blocks, blocks, (Matrix.reindexRingEquiv ℂ finSumFinEquiv).injective.eq_iff,
    Matrix.fromBlocks_inj] at h
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using
    congrArg (· * ((form n)⁻¹).val) h.1

private theorem of_tangent (X : Mat (n+n)) (hx : CurveTangent (rho n).range X) :
    ∃! Z : Mat n, tensor Z = X := by
  obtain ⟨a, ha, hd⟩ := hx
  choose g hg using fun t => (show ∃ g, rho n g = (a t).val from (a t).property)
  have hg0 : g 0 = 1 := by
    apply graph_injective (theta n)
    change rho n (g 0) = rho n 1
    rw [hg, ha, map_one]
    rfl
  simp only [← hg] at hd
  change ∀ i j, HasDerivAt (fun t => blocks (g t).val 0 0 (theta n (g t)).val i j) (X i j) 0 at hd
  let l (i : Fin n) := finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin n)
  let r (i : Fin n) := finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin n)
  let A : Mat n := fun i j => X (l i) (l j)
  let B : Mat n := fun i j => X (r i) (r j)
  have hA (i j : Fin n) : HasDerivAt (fun t => (g t).val i j) (A i j) 0 := by
    simpa only [l, A, blocks, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁] using hd (l i) (l j)
  have hB (i j : Fin n) : HasDerivAt (fun t => (theta n (g t)).val i j) (B i j) 0 := by
    simpa only [r, B, blocks, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂] using hd (r i) (r j)
  let Z := A * ((form n)⁻¹).val
  have hZ : Z * (form n).val = A := by
    unfold Z
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have he : tensor Z = X := by
    rw [tensor, ← deriv_theta (Z := Z) hg0 (by rw [hZ]; exact hA) hB, hZ]
    exact Matrix.ext fun i j => (deriv_blocks hA hB i j).unique (hd i j)
  exact ⟨Z, he, fun W hw => tensor_injective (hw.trans he.symm)⟩

private theorem tangent (Z : Mat n) : CurveTangent (rho n).range (tensor Z) := by
  let X := Z * (form n).val
  let g (t : ℂ) : ComplexGL n := ⟨exp (t • X), exp (-(t • X)),
    by simpa only [neg_neg] using exp_cancel (-(t • X)), exp_cancel _⟩
  have hg : g 0 = 1 := by
    apply Units.ext
    change exp ((0 : ℂ) • X) = 1
    simp
  let Y := ((form n)⁻¹).val * (-X)ᵀ * (form n).val
  have hY (i j : Fin n) : HasDerivAt (fun t => (theta n (g t)).val i j) (Y i j) 0 := by
    have hleft := deriv_mul (fun _ => ((form n)⁻¹).val) (fun t => ((g t)⁻¹).valᵀ) 0 (-X)ᵀ
      (fun i j => hasDerivAt_const _ _) (fun i j => by
        change HasDerivAt (fun t : ℂ => exp (-(t • X)) j i) ((-X) j i) 0
        simpa only [smul_neg] using exp_entries (-X) j i)
    have hprod := deriv_mul (fun t => ((form n)⁻¹).val * ((g t)⁻¹).valᵀ) (fun _ => (form n).val)
      (0 * ((g 0)⁻¹).valᵀ + ((form n)⁻¹).val * (-X)ᵀ) 0 hleft (fun i j => hasDerivAt_const _ _) i j
    simpa only [theta_val, Y, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] using hprod
  let b (t : ℂ) : (rho n).range := ⟨rho n (g t), g t, rfl⟩
  refine ⟨b, Subtype.ext (show rho n (g 0) = 1 by rw [hg, map_one]), ?_⟩
  rw [tensor, ← deriv_theta (Z := Z) hg (exp_entries X) hY]
  exact deriv_blocks (a := fun t => (g t).val) (exp_entries X) hY

end UnitaryAdjoint

open UnitaryAdjoint

theorem unitaryAdjoint : UnitaryAdjointStatement := by
  intro n
  refine ⟨fun X => ⟨of_tangent X, ?_⟩, conjugate, exchange⟩
  rintro ⟨Z, rfl, _⟩
  exact tangent Z

end Langlands.Stabilization.StandardModel
