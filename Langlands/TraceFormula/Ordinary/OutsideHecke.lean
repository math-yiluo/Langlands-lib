import Langlands.TraceFormula.Ordinary.OutsideContinuation
import Langlands.Covering.KazhdanPatterson.KPPartialHeckeFactor

/-! # The outside Euler blocks of an idele class character -/

noncomputable section
set_option autoImplicit false
open Classical Filter Polynomial
open scoped Topology ComplexConjugate
open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.LocalFactor.PadicAbelian Langlands.KazhdanPatterson

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Hecke

variable {K : Type} [Field K] [NumberField K]
  (χ : HeckeCharacter K) (k : ℝ) (hk : k ≠ 0)

/-- Tate's finite-place factor, with the twist measured in the root coordinate. -/
def block (v : FinitePlace K) : EulerBlock where
  q := Ideal.absNorm v.asIdeal
  hq := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  scale := k
  hs := hk
  poly := 1 - C (HeckeEulerProduct.coeff χ v 0) * X
  h0 := by simp

theorem factor (v : FinitePlace K) (s : ℂ) (t : ℝ) :
    (block χ k hk v).factor s t = lFactor (topologicalData v)
      ((χ * HeckeCharacter.normPower K (Complex.I * k * t)).finiteComponent v) s := by
  rw [finiteTateFactor_mul_normPower, HeckeEulerProduct.lFactor_eq, EulerBlock.factor,
    EulerBlock.denominator, EulerBlock.argument_eq]
  simp only [block, eval_sub, eval_one, eval_mul, eval_C, eval_X, HeckeEulerProduct.coeff,
    spectralVariable, HeckeEulerProduct.residueCardinality_eq]
  split <;> simp

theorem factor_zero (v : FinitePlace K) (s : ℂ) :
    (block χ k hk v).factor s 0 = lFactor (topologicalData v) (χ.finiteComponent v) s := by
  rw [factor, finiteTateFactor_mul_normPower]
  simp

theorem opposite (hχ : χ.IsUnitary) (v : FinitePlace K) :
    (block χ k hk v).Opposite (block χ⁻¹ (-k) (neg_ne_zero.mpr hk) v) := by
  refine ⟨rfl, rfl, fun z => ?_⟩
  have hunit : ‖(χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ)‖ = 1 := hχ _
  have he : HeckeEulerProduct.coeff χ⁻¹ v 0 = conj (HeckeEulerProduct.coeff χ v 0) := by
    have hinv : (topologicalData v).multiplicativeConductor (χ⁻¹.finiteComponent v) =
        (topologicalData v).multiplicativeConductor (χ.finiteComponent v) :=
      multiplicativeConductor_inv_eq (topologicalData v) (χ.finiteComponent v)
    rw [HeckeEulerProduct.coeff, HeckeEulerProduct.coeff, hinv]
    split
    · simp [spectralVariable]
      exact (Units.val_inv_eq_inv_val _).trans (Complex.inv_eq_conj hunit)
    · simp
  simp [block, he]

/-- The finite part of the Hecke L-function with the places in `V` removed. -/
def value : Finset (FinitePlace K) → ℂ → ℂ :=
  (exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose

variable (V : Finset (FinitePlace K))

theorem mero : MeromorphicOn (value χ V) Set.univ :=
  fun z _ => (exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose_spec.1 V z

theorem hasEulerProduct :
    HasEulerProduct (V : Set (FinitePlace K))ᶜ (block χ k hk) (value χ V) := by
  refine ⟨(exists_meromorphic_partialHeckeEulerProduct χ).choose, fun s hs => ?_⟩
  obtain ⟨hp, hn⟩ := (exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose_spec.2 V s hs
  refine ⟨?_, hn⟩
  rw [← hasProd_subtype_iff_mulIndicator]
  exact hp.congr_fun fun v => factor_zero χ k hk v.val s

def partialL : PartialL := PartialL.ofEulerProduct k hk (mero χ V) (hasEulerProduct χ k hk V)

theorem product : HasEulerProduct (V : Set (FinitePlace K))ᶜ (block χ k hk)
    (partialL χ k hk V).value := hasEulerProduct χ k hk V

theorem finiteOrder_iff : (partialL χ k hk V).FiniteOrder ↔ (partialL χ k hk ∅).FiniteOrder := by
  have hf : HasEulerProduct Set.univ (block χ k hk) (partialL χ k hk ∅).value := by
    simpa only [Finset.coe_empty, Set.compl_empty] using product χ k hk ∅
  have hg : HasEulerProduct (Set.univ \ (V : Set (FinitePlace K))) (block χ k hk)
      (partialL χ k hk V).value := by
    simpa only [Set.compl_eq_univ_sdiff] using product χ k hk V
  exact PartialL.finiteOrder_change_iff (Set.subset_univ _) hf hg

end Langlands.TraceFormula.Ordinary.OutsideRatios.Hecke
