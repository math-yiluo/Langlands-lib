import Langlands.Stabilization.TwistedElliptic.UnitaryTorusObstruction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Determinants of the two transported forms -/

open Matrix

namespace Langlands.Stabilization.TwistedElliptic
namespace UnitaryTorusObstruction

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℂ
local notation "M₆" => Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ

private theorem skew_diag {A : M₂} (h : Aᵀ = -A) (i : Fin 2) : A i i = 0 := by
  have e : A i i = -A i i := congrFun (congrFun h i) i
  linear_combination e / 2

private theorem plane {A : M₂} (h : Aᵀ = -A) (T : M₂) :
    Tᵀ * A * T = T.det • A := by
  have e : A 1 0 = -A 0 1 := congrFun (congrFun h 0) 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, skew_diag h, e] <;> ring

private theorem lower {B C T : M₂} (hC : Cᵀ = -C) (hB : Bᵀ = -B)
    (h : Tᵀ * C * T = Bᴴ) (hCB : C * B = -1) :
    T.det = -(Complex.normSq (B 0 1) : ℂ) := by
  have e : T.det • (-1 : M₂) = Bᴴ * B := by
    rw [← hCB, ← Matrix.smul_mul, ← plane hC, h]
  have f := congrFun (congrFun e 1) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, skew_diag hB, Complex.star_def,
    Complex.normSq_eq_conj_mul_self, neg_eq_iff_eq_neg] using f

private theorem upper {V : M₄} {b : ℂ} (h : (b • V)ᴴ = b • V) (hV : V * Vᵀ = 1)
    (hd : V.det = -1) : (b • V).det = -(Complex.normSq (b ^ 2) : ℂ) := by
  have e : (b • V) * (b • V)ᵀ = (b ^ 2) • (1 : M₄) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hV, smul_smul, pow_two]
  have f := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul, conjTranspose_transpose_eq_transpose_conjTranspose, h,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul, mul_eq_one_comm.mp hV,
    smul_smul, ← pow_two, conjTranspose_smul, conjTranspose_one] at f
  have g : b ^ 2 = star (b ^ 2) := by simpa using congrFun (congrFun f 0) 0
  rw [det_smul, Fintype.card_fin, hd, Complex.normSq_eq_conj_mul_self, ← Complex.star_def, ← g]
  ring

private theorem blocks {B : M₆}
    (h : (fromBlocks (-1) 0 0 1 : M₆) * B = B * fromBlocks (-1) 0 0 1) :
    ∃ (A : M₄) (T : M₂), B = fromBlocks A 0 0 T := by
  rw [← fromBlocks_toBlocks B] at h ⊢
  simp only [fromBlocks_multiply, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg,
    Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, fromBlocks_inj] at h
  refine ⟨B.toBlocks₁₁,B.toBlocks₂₂,?_⟩
  rw [fromBlocks_inj]
  refine ⟨rfl,?_,?_,rfl⟩
  · ext i j
    have e := congrFun (congrFun h.2.1 i) j
    rw [Matrix.neg_apply] at e
    rw [Matrix.zero_apply]
    linear_combination -e / 2
  · ext i j
    have e := congrFun (congrFun h.2.2.1 i) j
    rw [Matrix.neg_apply] at e
    rw [Matrix.zero_apply]
    linear_combination e / 2

private theorem identities {H K Y W : M₆} (hk : K * K = -1) (hh : Hᵀ * K * H = Kᴴ)
    (hw : W * Y = 1) (hy : Y * W = 1) :
    let B := Y * K * Yᵀ
    let C := Wᵀ * K * W
    let X := Y * H * Yᴴ
    C * B = -1 ∧ Xᵀ * C * X = Bᴴ := by
  constructor
  · have e := congrArg Matrix.transpose hy
    rw [transpose_mul, transpose_one] at e
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W Y, hw, Matrix.one_mul,
      ← Matrix.mul_assoc K K, hk, Matrix.neg_mul, e, Matrix.mul_neg]
  · have e := congrArg Matrix.transpose hw
    rw [transpose_mul, transpose_one] at e
    simp only [transpose_mul, conjTranspose_mul, conjTranspose_transpose_eq_transpose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc W Y, hw, Matrix.one_mul, ← Matrix.mul_assoc Yᵀ Wᵀ,
      e]
    rw [← Matrix.mul_assoc K H, ← Matrix.mul_assoc Hᵀ (K * H), ← Matrix.mul_assoc Hᵀ K, hh]

private theorem compare {A : M₄} {B : M₂} {C : M₆} {V : M₄} {T : M₂} {b : ℂ}
    (hC : Cᵀ = -C)
    (hB : (fromBlocks A 0 0 B)ᵀ = -fromBlocks A 0 0 B)
    (hCB : C * fromBlocks A 0 0 B = -1)
    (h : (fromBlocks (b • V) 0 0 T)ᵀ * C * fromBlocks (b • V) 0 0 T =
      (fromBlocks A 0 0 B)ᴴ) :
    T.det = -(Complex.normSq (B 0 1) : ℂ) := by
  rw [← fromBlocks_toBlocks C] at hC hCB h
  rw [← fromBlocks_one (l := Fin 4) (m := Fin 2)] at hCB
  simp only [fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply, fromBlocks_conjTranspose,
    transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, fromBlocks_inj]
    at hC hB hCB h
  exact lower hC.2.2.2 hB.2.2.2 h.2.2.2 hCB.2.2.2

end UnitaryTorusObstruction

open UnitaryTorusObstruction in
theorem unitaryTorusObstruction : UnitaryTorusObstructionStatement := by
  intro H K Y W N hH hdet hK hk hh hw hy hn hN b V T hV hd he
  let D : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ := fromBlocks (-1) 0 0 1
  change D * Y = Y * N at hn
  have hD : Dᵀ = D := by simp [D, fromBlocks_transpose]
  have hB : D * (Y * K * Yᵀ) = Y * K * Yᵀ * D := by
    have e := congrArg Matrix.transpose hn
    rw [transpose_mul, transpose_mul, hD] at e
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hn, Matrix.mul_assoc Y N, hN,
      ← Matrix.mul_assoc Y, Matrix.mul_assoc, ← e, ← Matrix.mul_assoc]
  obtain ⟨A,B,hAB⟩ := blocks hB
  have hs : (Y * K * Yᵀ)ᵀ = -(Y * K * Yᵀ) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hK, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have hc : (Wᵀ * K * W)ᵀ = -(Wᵀ * K * W) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hK, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  obtain ⟨hCB,hx⟩ := identities hk hh hw hy
  rw [hAB] at hs hCB
  rw [he,hAB] at hx
  have ht := compare hc hs hCB hx
  have hherm : (Y * H * Yᴴ)ᴴ = Y * H * Yᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  rw [he, fromBlocks_conjTranspose, fromBlocks_inj] at hherm
  have hu := upper hherm.1 hV hd
  have h0 : Y.det ≠ 0 := by
    have e := congrArg Matrix.det hy
    rw [det_mul, det_one] at e
    exact left_ne_zero_of_mul_eq_one e
  have hf := congrArg Matrix.det he
  rw [det_mul, det_mul, det_conjTranspose, hdet, det_fromBlocks_zero₂₁, ht, hu, Complex.star_def,
    mul_neg_one, neg_mul, Complex.mul_conj, neg_mul_neg] at hf
  have hf' : -Complex.normSq Y.det = Complex.normSq (b ^ 2) * Complex.normSq (B 0 1) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, Complex.ofReal_mul, hf]
  have hneg := neg_lt_zero.mpr (Complex.normSq_pos.mpr h0)
  rw [hf'] at hneg
  exact (not_lt_of_ge (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))) hneg

end Langlands.Stabilization.TwistedElliptic
