import Langlands.TraceFormula.RegularMatchedFiniteTensor
import Langlands.TraceFormula.BaseChangeLocalTensorTest

/-! # Finite tensor expansions of local Weil-restricted tests -/

noncomputable section

open IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis Langlands.Hecke
open scoped NumberField FiniteExtension Classical

namespace Langlands.TraceFormula

universe u v

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ) (s : Finset (FinitePlace K))

local notation "SU" => numberFieldExceptionalPreimage (L := L) s
local notation "Test" w => SchwartzBruhat (FiniteLocalGL L n w)
local notation "LocalGroup" v => GeneralLinear n (LocalBaseChangeAlgebra K L (Sum.inr v))

/-- A grouped finite test has a finite tensor expansion, and the expansions at
the members of a finite level multiply by taking the product of their indices. -/
def WeilFiniteTensorExpansionStatement : Prop :=
  (∀ (v : FinitePlace K) (F : SchwartzBruhat (LocalGroup v)),
    ∃ (d : ℕ) (c : Fin d → ℂ) (g : Fin d → ∀ q : FinitePlacesAbove L v, Test q.1),
      ∀ x, ∑ k, c k * finiteWeilProductTest K L n v (g k) x = F x) ∧
  ∀ (I : s → Type v) [∀ p, Fintype (I p)] (c : ∀ p : s, I p → ℂ)
    (g : ∀ p : s, I p → ∀ q : FinitePlacesAbove L p.1, Test q.1)
    (x : ∀ p : s, LocalGroup p.1),
    ∑ k : ∀ p : s, I p, (∏ p, c p (k p)) * ∏ p,
        finiteWeilLocalTensorTest K L n s (upperFiniteTestFamily K L n s (fun a => g a (k a)))
          p (x p) =
      ∏ p : s, ∑ j : I p, c p j * finiteWeilProductTest K L n p.1 (g p j) (x p)

theorem weilFiniteTensorExpansion : WeilFiniteTensorExpansionStatement.{u, v} K L n s := by
  classical
  constructor
  · intro p F
    let e := (finiteTensorGLCoordinates K L p n).toHomeomorph
    let f := TestFunction.pullback e.symm F
    have hspan : f ∈ Submodule.span ℂ (Set.range SchwartzBruhat.piTensor) := by
      rw [SchwartzBruhat.span_piTensor]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
    let i := (Fintype.equivFin ↥c.support).symm
    refine ⟨_, fun k => c (i k).1, fun k => (i k).1, ?_⟩
    intro x
    have hcx := congrArg (fun t : SchwartzBruhat _ => t (e x)) hc
    change (∑ g ∈ c.support, c g • SchwartzBruhat.piTensor g) (e x) = F (e.symm (e x)) at hcx
    rw [e.symm_apply_apply] at hcx
    rw [← hcx]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, finiteWeilProductTest, TestFunction.pullback_apply]
    rw [← Finset.sum_attach c.support]
    exact i.sum_comp (fun j : ↥c.support => c j.1 * SchwartzBruhat.piTensor j.1 (e x))
  · intro I _ c g x
    simp only [finiteWeilLocalTensorTest_upperFiniteTestFamily, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum
      (fun p j => c p j * finiteWeilProductTest K L n p.1 (g p j) (x p))).symm

end Langlands.TraceFormula
