import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryArithmetic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain

/-! # The arithmetic unitary data over the fourth cyclotomic field -/

noncomputable section
open Matrix IntermediateField NumberField.ComplexEmbedding
open scoped ComplexConjugate

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.SU3Root GroupScheme.HermitianMatrix

namespace PairExpansionUnitary

set_option backward.isDefEq.respectTransparency false

local notation "K" => AlgebraicClosure ℚ

private theorem quadratic : ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : Algebra.IsQuadraticExtension ℚ E)
    (i : E), i ^ 2 = -1 := by
  let E := CyclotomicField 4 ℚ
  let : Algebra ℚ E := CyclotomicField.algebra 4 ℚ
  have : IsCyclotomicExtension {4} ℚ E := CyclotomicField.isCyclotomicExtension 4 ℚ
  have hq : Algebra.IsQuadraticExtension ℚ E := ⟨by
    rw [IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide⟩
  exact ⟨E, inferInstance, inferInstance, hq, _,
    ((IsCyclotomicExtension.zeta_spec 4 ℚ E).pow (by decide)
      (show 4 = 2 * 2 by decide)).eq_neg_one_of_two_right⟩

private theorem complex_action : ∃ σ : Gal ℚ, σ * σ = 1 ∧
    ∀ (x : K) (n : ℕ), n ≠ 0 → x ^ n = 1 → σ x * x = 1 := by
  let φ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨τ, hτ⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) φ (conjugate φ) (by ext; simp)
  have hc : IsConj φ τ.symm := hτ.symm
  refine ⟨τ.symm, ?_, ?_⟩
  · ext x
    exact isConj_apply_apply hc x
  · intro x n hn hx
    have h : φ x ^ n = 1 := by rw [← map_pow, hx, map_one]
    apply φ.injective
    rw [map_mul, hc.eq, map_one, mul_comm]
    change φ x * conj (φ x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one h hn]
    simp

variable {E : Type} [Field E] [Algebra ℚ E] [Algebra.IsQuadraticExtension ℚ E]
  [Algebra.IsSeparable ℚ E] (j : E →ₐ[ℚ] K) (i : E)

private theorem action_cases (τ : Gal ℚ) :
    (∀ x, τ (j x) = j x) ∨ ∀ x, τ (j x) = j (conjugation ℚ E x) := by
  let : Algebra E K := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : Normal ℚ E := Algebra.IsQuadraticExtension.normal ℚ E
  have h (x : E) : τ (j x) = j (τ.restrictNormal E x) :=
    (AlgHom.restrictNormal_commutes τ.toAlgHom E x).symm
  by_cases he : τ.restrictNormal E = 1
  · exact Or.inl fun x => by rw [h, he]; rfl
  · exact Or.inr fun x => by rw [h, conjugation_unique ℚ E _ he]

private theorem i_action (hi : i ^ 2 = -1) (σ : Gal ℚ) (hs : σ (j i) * j i = 1) :
    σ (j i) ≠ j i ∧ conjugation ℚ E i = -i := by
  have h : j i * j i = -1 := by rw [← sq, ← map_pow, hi, map_neg, map_one]
  have hne : σ (j i) ≠ j i := by
    intro he
    rw [he, h] at hs
    norm_num at hs
  refine ⟨hne, j.injective ?_⟩
  have hj := (action_cases j σ).resolve_left fun he => hne (he i)
  have hn : j i ≠ 0 := by intro he; rw [he, mul_zero] at hs; exact zero_ne_one hs
  change j (conjugation ℚ E i) = j (-i)
  apply mul_right_cancel₀ hn
  rw [← hj, hs, map_neg, neg_mul, h, neg_neg]

omit [Algebra.IsQuadraticExtension ℚ E] [Algebra.IsSeparable ℚ E] in
private theorem branch_locally_constant : IsLocallyConstant (fun σ : Gal ℚ => σ (j i) ≠ j i) := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) (j i))
  apply InnerFormCochain.isLocallyConstant_of_fixing _ ℚ⟮j i⟯
  intro σ τ ht
  have h := (mem_fixingSubgroup_iff _ _).mp ht _ (mem_adjoin_simple_self ℚ (j i))
  change (σ (τ (j i)) ≠ j i) = _
  rw [h]

private def orthogonalForm : Form (fieldInvolution ℚ E) (Fin 4) := by
  let P := diagonal ![(1 : E), 1, 1, -1]
  have h : P * P = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    fin_cases k <;> simp
  refine ⟨⟨P, P, h, h⟩, ?_⟩
  change HermitianMatrix.adjoint _ P = P
  ext a b
  fin_cases a <;> fin_cases b <;> simp [P, HermitianMatrix.adjoint]

private def alternatingForm (hi : i ^ 2 = -1) (hc : conjugation ℚ E i = -i) :
    Form (fieldInvolution ℚ E) (Fin 4) := by
  let A := !![0, 0, 0, i; 0, 0, -i, 0; 0, i, 0, 0; -i, 0, 0, 0]
  have h : A * A = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_four, ← sq, hi]
  refine ⟨⟨A, A, h, h⟩, ?_⟩
  change HermitianMatrix.adjoint _ A = A
  ext a b
  fin_cases a <;> fin_cases b <;> simp [A, HermitianMatrix.adjoint, hc]

private theorem orthogonalForm_map :
    (((orthogonalForm (E := E)).gram⁻¹ : GeneralLinearGroup (Fin 4) E) :
      Matrix (Fin 4) (Fin 4) E).map j = diagonal ![1, 1, 1, -1] := by
  change (diagonal ![(1 : E), 1, 1, -1]).map j = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private theorem alternatingForm_map (hi : i ^ 2 = -1) (hc : conjugation ℚ E i = -i) :
    (((alternatingForm i hi hc).gram⁻¹ : GeneralLinearGroup (Fin 4) E) :
      Matrix (Fin 4) (Fin 4) E).map j = j i •
        !![(0 : K), 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] := by
  change (!![0, 0, 0, i; 0, 0, -i, 0; 0, i, 0, 0; -i, 0, 0, 0]).map j = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp

end PairExpansionUnitary

open PairExpansionUnitary in
theorem pairExpansionUnitaryArithmetic : PairExpansionUnitaryArithmeticStatement := by
  unfold PairExpansionUnitaryArithmeticStatement
  intro k p j₀
  obtain ⟨E, _, _, hq, i, hi⟩ := quadratic
  let j : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨σ, hσ, hnorm⟩ := complex_action
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (show 0 < 4 by decide)
  have hj : j i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have hs := hnorm (j i) 4 (by decide) (by rw [show 4 = 2 * 2 by decide, pow_mul, hj]; norm_num)
  obtain ⟨hne, hc⟩ := i_action j i hi σ hs
  refine ⟨E, inferInstance, inferInstance, hq, inferInstance, j, orthogonalForm,
    alternatingForm i hi hc, j i, σ, a, (fun τ => τ (j i) ≠ j i), orthogonalForm_map j,
    alternatingForm_map j i hi hc, hj, hσ, ha, hnorm a 8 (by decide) ?_,
    branch_locally_constant j i, hne, ?_⟩
  · rw [show 8 = 4 * 2 by decide, pow_mul, ha]
    norm_num
  · intro τ
    constructor
    · intro h
      refine (action_cases j τ).resolve_right fun e => h ?_
      change τ (j i) ≠ j i
      have hσact := (action_cases j σ).resolve_left fun u => hne (u i)
      rwa [e i, ← hσact i]
    · exact fun h => (action_cases j τ).resolve_left fun e => h (e i)

end Langlands.Stabilization.TwistedElliptic
