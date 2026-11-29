import Langlands.Analysis.CompactPolynomialReproducingWeight
import Langlands.Global.ArchimedeanIwasawaChart
import Langlands.TraceFormula.ArchimedeanCompactPolynomialRankStatement
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Reproducing weights of bounded degree on the standard infinite compact -/

noncomputable section

open MeasureTheory MvPolynomial
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.TraceFormula.ArchimedeanUnitary

open Langlands.Global Langlands.Global.ArchimedeanGL

private theorem totalDegree_aeval_le_of_linear {J : Type*} (q : J → MvPolynomial J ℂ)
    (hq : ∀ i, (q i).totalDegree ≤ 1) (p : MvPolynomial J ℂ) :
    (aeval q p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hq i))

private theorem finrank_restrictDegree_le {ι : Type*} [Fintype ι] (m : ℕ) :
    Module.finrank ℂ (restrictDegree ι ℂ m) ≤ (m + 1) ^ Fintype.card ι := by
  classical
  let S : Set (ι →₀ ℕ) := {b | ∀ i, b i ≤ m}
  let f (b : S) (i : ι) : Fin (m + 1) := ⟨b.val i, Nat.lt_succ_of_le (b.property i)⟩
  have hf : Function.Injective f := fun b c h =>
    Subtype.ext (Finsupp.ext fun i => congrArg (fun g => (g i).val) h)
  let : Fintype S := Fintype.ofInjective f hf
  change Module.finrank ℂ (restrictSupport ℂ S) ≤ _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ S)]
  simpa using Fintype.card_le_of_injective _ hf

universe uF

variable (F : Type uF) [Field F] [NumberField F] (n : ℕ)

local notation "A" => ArchimedeanMatrix F n
local notation "J" => Fin (Module.finrank ℝ (ArchimedeanMatrix F n))
local notation "K" => standardInfiniteCompact F n
local notation "P" => MvPolynomial J ℂ

private def weightMap : P →ₗ[ℂ] C(K, ℂ) where
  toFun := compactCoordinatePolynomial F n
  map_add' p q := by simp [compactCoordinatePolynomial]
  map_smul' c p := by simp [compactCoordinatePolynomial]

/-- Restrictions to the standard compact group of coordinate polynomials of total
degree at most `m`. -/
def compactPolynomialWeights (m : ℕ) : Submodule ℂ C(K, ℂ) :=
  (restrictTotalDegree J ℂ m).map (weightMap F n)

instance (m : ℕ) : FiniteDimensional ℂ (compactPolynomialWeights F n m) :=
  inferInstanceAs (FiniteDimensional ℂ ((restrictTotalDegree J ℂ m).map (weightMap F n)))

theorem compactPolynomialWeights_finrank_le (m : ℕ) :
    Module.finrank ℂ (compactPolynomialWeights F n m) ≤ (m + 1) ^ Module.finrank ℝ A := by
  exact (Submodule.finrank_map_le _ _).trans ((Submodule.finrank_mono
    (restrictTotalDegree_le_restrictDegree J ℂ m)).trans
    (by simpa using finrank_restrictDegree_le (ι := J) m))

private def linearCoordinatePolynomial (L : A →ₗ[ℝ] A) (i : J) : P :=
  ∑ j, C (((Module.finBasis ℝ A).equivFun (L (Module.finBasis ℝ A j)) i : ℝ) : ℂ) * X j

private theorem totalDegree_linearCoordinatePolynomial (L : A →ₗ[ℝ] A) (i : J) :
    (linearCoordinatePolynomial F n L i).totalDegree ≤ 1 := by
  unfold linearCoordinatePolynomial
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le_iff.mpr fun j _ => ?_)
  exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])

private theorem eval_linearCoordinatePolynomial (L : A →ₗ[ℝ] A) (i : J) (a : A) :
    (linearCoordinatePolynomial F n L i).eval
      (fun j => ((Module.finBasis ℝ A).equivFun a j : ℂ)) =
        ((Module.finBasis ℝ A).equivFun (L a) i : ℂ) := by
  let b := Module.finBasis ℝ A
  change (linearCoordinatePolynomial F n L i).eval (fun j => (b.equivFun a j : ℂ)) = _
  simp only [linearCoordinatePolynomial, map_sum, map_mul, eval_C, eval_X]
  have h := congrArg (fun z => b.equivFun (L z) i) (b.sum_equivFun a)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact_mod_cast (by simpa only [mul_comm] using h)

private theorem compactPolynomialWeights_comp (m : ℕ) (φ : C(K, K))
    (L : A →ₗ[ℝ] A) (hL : ∀ k, compactMatrix F n (φ k) = L (compactMatrix F n k))
    (f : compactPolynomialWeights F n m) :
    f.val.comp φ ∈ compactPolynomialWeights F n m := by
  obtain ⟨p, hp, he⟩ := f.property
  change compactCoordinatePolynomial F n p = f.val at he
  let q := linearCoordinatePolynomial F n L
  refine ⟨aeval q p, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_aeval_le_of_linear q (totalDegree_linearCoordinatePolynomial F n L) p).trans
      ((mem_restrictTotalDegree _ _ _).mp hp)), ?_⟩
  ext k
  change compactCoordinatePolynomial F n (aeval q p) k = f.val (φ k)
  rw [← he, compactCoordinatePolynomial_apply, compactCoordinatePolynomial_apply, hL]
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 1
  apply congrArg (MvPolynomial.eval (σ := J) (R := ℂ))
  funext i
  rw [MvPolynomial.aeval_eq_eval]
  exact eval_linearCoordinatePolynomial F n L i (compactMatrix F n k)

/-- The polynomial-weight space is invariant under left translation. -/
theorem compactPolynomialWeights_leftTranslate (m : ℕ) (a : K)
    (f : compactPolynomialWeights F n m) :
    f.val.comp ⟨fun k => a * k, continuous_const.mul continuous_id⟩ ∈
      compactPolynomialWeights F n m := by
  refine compactPolynomialWeights_comp F n m _
    (LinearMap.mulLeft ℝ (compactMatrix F n a)) (fun k => ?_) f
  change (archimedeanGLCoordinates F n (a.val * k.val)).val = _
  rw [map_mul]
  rfl

/-- The polynomial-weight space is invariant under right translation. -/
theorem compactPolynomialWeights_rightTranslate (m : ℕ) (a : K)
    (f : compactPolynomialWeights F n m) :
    f.val.comp ⟨fun k => k * a, continuous_id.mul continuous_const⟩ ∈
      compactPolynomialWeights F n m := by
  refine compactPolynomialWeights_comp F n m _
    (LinearMap.mulRight ℝ (compactMatrix F n a)) (fun k => ?_) f
  change (archimedeanGLCoordinates F n (k.val * a.val)).val = _
  rw [map_mul]
  rfl

omit [NumberField F] in
/-- Inversion on the standard compact subgroup is the real-linear adjoint on
matrix coordinates. -/
theorem compactMatrix_inv (k : K) :
    compactMatrix F n k⁻¹ = star (compactMatrix F n k) := by
  let g := archimedeanGLCoordinates F n k.val
  have hg : g.val ∈ unitary A :=
    (mem_standardInfiniteCompact_iff_mem_unitary F n k.val).mp k.property
  have h : star g.val = (g⁻¹).val :=
    g.eq_inv_of_mul_eq_one_left (Unitary.mul_star_self_of_mem hg)
  simpa only [compactMatrix, ContinuousMap.coe_mk, Subgroup.coe_inv, map_inv, g] using h.symm

/-- Inversion preserves the degree bound on this compact group's matrix
polynomials. -/
theorem compactPolynomialWeights_inv (m : ℕ) (f : compactPolynomialWeights F n m) :
    f.val.comp ⟨Inv.inv, continuous_inv⟩ ∈ compactPolynomialWeights F n m :=
  compactPolynomialWeights_comp F n m _ (starLinearEquiv ℝ : A ≃ₗ[ℝ] A).toLinearMap
    (compactMatrix_inv F n) f

/-- Conjugation simply conjugates the coefficients of the polynomial. -/
theorem compactPolynomialWeights_star (m : ℕ) (f : compactPolynomialWeights F n m) :
    star f.val ∈ compactPolynomialWeights F n m := by
  obtain ⟨p, hp, he⟩ := f.property
  change compactCoordinatePolynomial F n p = f.val at he
  let q := MvPolynomial.map (starRingEnd ℂ) p
  have hdeg : q.totalDegree = p.totalDegree := by
    unfold q MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective p (starRingEnd ℂ).injective]
  refine ⟨q, (mem_restrictTotalDegree _ _ _).mpr (hdeg.le.trans
    ((mem_restrictTotalDegree _ _ _).mp hp)), ?_⟩
  ext k
  rw [← he, ContinuousMap.star_apply]
  change compactCoordinatePolynomial F n q k = (starRingEnd ℂ) (compactCoordinatePolynomial F n p k)
  rw [compactCoordinatePolynomial_apply, compactCoordinatePolynomial_apply, MvPolynomial.map_eval]
  congr 1
  apply congrArg (MvPolynomial.eval (σ := J) (R := ℂ))
  funext i
  exact (Complex.conj_ofReal _).symm

/-- Evaluation at the identity on degree-`m` weights is integration against another
degree-`m` weight with a polynomial `L¹` bound. -/
theorem exists_compactPolynomialReproducingWeight
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (m : ℕ) : ∃ p : P, p.totalDegree ≤ m ∧
      (∀ q : P, q.totalDegree ≤ m → ∫ k, compactCoordinatePolynomial F n p k *
        compactCoordinatePolynomial F n q k ∂ν = compactCoordinatePolynomial F n q 1) ∧
      (∫ k, ‖compactCoordinatePolynomial F n p k‖ ∂ν) ≤
        ((m : ℝ) + 1) ^ Module.finrank ℝ A + 1 := by
  obtain ⟨w, hw, hn⟩ := Langlands.Analysis.exists_reproducingWeight_of_leftTranslations ν
    (compactPolynomialWeights F n m) (compactPolynomialWeights_leftTranslate F n m)
    (compactPolynomialWeights_star F n m)
  obtain ⟨p, hp, he⟩ := w.property
  change compactCoordinatePolynomial F n p = w.val at he
  refine ⟨p, (mem_restrictTotalDegree _ _ _).mp hp, fun q hq => ?_, ?_⟩
  · rw [he]
    exact hw ⟨compactCoordinatePolynomial F n q, ⟨q, (mem_restrictTotalDegree _ _ _).mpr hq, rfl⟩⟩
  · rw [he]
    have hr : (Module.finrank ℂ (compactPolynomialWeights F n m) : ℝ) ≤
        ((m : ℝ) + 1) ^ Module.finrank ℝ A := by
      exact_mod_cast compactPolynomialWeights_finrank_le F n m
    linarith

end Langlands.TraceFormula.ArchimedeanUnitary
