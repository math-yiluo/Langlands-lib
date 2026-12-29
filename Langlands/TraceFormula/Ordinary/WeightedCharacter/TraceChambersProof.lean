import Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisContinuationProof
import Langlands.Analysis.OperatorTraceStrongContinuity

/-! # The analytic chamber criterion for unitary shifts -/

noncomputable section
open Filter Langlands.GMFamily Langlands.Analysis.OperatorIdeals
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w

namespace TraceChambers

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The continuous trace pairing with a fixed trace-class operator on the right. -/
def tracePair (B : H →L[ℂ] H) (hB : IsTraceClass B) : (H →L[ℂ] H) →L[ℂ] ℂ where
  toFun T := operatorTrace (T.comp B)
  map_add' T U := by
    rw [ContinuousLinearMap.add_comp]
    exact operatorTrace_add _ _ (isTraceClass_postcomp B T hB) (isTraceClass_postcomp B U hB)
  map_smul' c T := by
    rw [ContinuousLinearMap.smul_comp]
    exact operatorTrace_smul c _ (isTraceClass_postcomp B T hB)
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro T
    have hb : ∀ᶠ U in 𝓝 T, ‖U‖ ≤ ‖T‖ + 1 :=
      (continuousAt_id.norm.eventually (gt_mem_nhds (lt_add_one ‖T‖))).mono fun _ h => le_of_lt h
    refine operatorTrace_comp_tendsto_of_strong (A := fun U => U) (A₀ := T) B hB
      (by positivity) hb ?_
    intro z
    exact (continuous_id.clm_apply (continuous_const (y := z))).continuousAt

theorem tracePair_eq (B : H →L[ℂ] H) (hB : IsTraceClass B) (T : H →L[ℂ] H) :
    tracePair B hB T = operatorTrace (B.comp T) := by
  change operatorTrace (T.comp B) = _
  simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using
    (operatorTraceCyclicity H H B T (ContinuousLinearMap.id ℂ H) hB).2.2

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    {N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S} {I : StrongDual ℝ a → H →L[ℂ] H}

omit [CompleteSpace H] [FiniteDimensional ℝ E] in
theorem shift_zero (x : StrongDual ℝ a) (S : Finset E) :
    shift a N x S 0 = ContinuousLinearMap.id ℂ H := by
  ext z
  change (N S x).symm (N S (x + 0) z) = z
  rw [add_zero, LinearIsometryEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
theorem traced_zero (x : StrongDual ℝ a) (S : Finset E) :
    traced a N I x S 0 = operatorTrace (I x) := by
  rw [traced, shift_zero, ContinuousLinearMap.id_comp]

omit [CompleteSpace H] in
theorem RankOneTransitions.wall (hN : RankOneTransitions R a N)
    (x : StrongDual ℝ a) {S S' : Finset E} (hS : S ∈ parabolics R a)
    (hS' : S' ∈ parabolics R a) {v : a} (hv : IsAdjacentAlong R a S S' v)
    {Λ : StrongDual ℝ a} (hΛ : Λ v = 0) : shift a N x S Λ = shift a N x S' Λ := by
  have eq := hN S hS S' hS' v hv x (x + Λ) (by rw [add_apply, hΛ, add_zero])
  ext z
  have e := congrArg (fun f : K S' ≃ₗᵢ[ℂ] K S => f (N S' (x + Λ) z)) eq
  change N S x ((N S' x).symm (N S' (x + Λ) z)) =
    N S (x + Λ) ((N S' (x + Λ)).symm (N S' (x + Λ) z)) at e
  rw [LinearIsometryEquiv.symm_apply_apply] at e
  change (N S x).symm (N S (x + Λ) z) = (N S' x).symm (N S' (x + Λ) z)
  rw [← e, LinearIsometryEquiv.symm_apply_apply]

theorem AnalyticFactorization.traceClass (hI : AnalyticFactorization R a N I)
    (x : StrongDual ℝ a) : IsTraceClass (I x) := by
  obtain ⟨B, A, C, hB, he, -⟩ := hI x
  rw [he.self_of_nhds]
  exact isTraceClass_sandwich B (A x) (C x) hB

theorem AnalyticFactorization.analytic (hI : AnalyticFactorization R a N I)
    (x : StrongDual ℝ a) (S : Finset E) (hS : S ∈ parabolics R a) :
    AnalyticAt ℝ (fun p : StrongDual ℝ a × StrongDual ℝ a => traced a N I p.1 S p.2) (x, 0) := by
  obtain ⟨B, A, C, hB, he, ha⟩ := hI x
  refine ((((tracePair B hB).restrictScalars ℝ).analyticAt _).comp (ha S hS)).congr ?_
  have hf : Tendsto Prod.fst (𝓝 (x, (0 : StrongDual ℝ a))) (𝓝 x) := continuousAt_fst
  filter_upwards [hf.eventually he] with p hp
  change tracePair B hB ((C p.1).comp ((shift a N p.1 S p.2).comp (A p.1))) = _
  rw [tracePair_eq, traced, hp]
  exact (operatorTraceCyclicity H H B ((shift a N p.1 S p.2).comp (A p.1)) (C p.1) hB).2.2.symm

theorem analyticChambers (hN : RankOneTransitions R a N) (hI : AnalyticFactorization R a N I) :
    AnalyticChambers R a (traced a N I) := by
  intro x
  refine ⟨IsFamilyGerm.of_analytic ?_ ?_, hI.analytic x⟩
  · intro S hS
    exact (hI.analytic x S hS).comp (f := fun Λ => (x, Λ)) (analyticAt_const.prod analyticAt_id)
  · refine Eventually.of_forall fun Λ S hS S' hS' v hv hΛ => ?_
    unfold traced
    rw [hN.wall x hS hS' hv hΛ]

end TraceChambers

open TraceChambers

theorem traceChambers : TraceChambersStatement.{u,v,w} := by
  intro E _ _ _ R a hR ha H _ _ _ K _ _ N I hN hI
  have hT := analyticChambers hN hI
  obtain ⟨hw, han⟩ := hT.weight_analytic hR ha
  refine ⟨hI.traceClass, fun x S Λ => isTraceClass_postcomp _ _ (hI.traceClass x),
    fun x S => traced_zero x S, hT, hw, han, ?_⟩
  intro hc x
  rw [LeviWeights.central hR ha (hT x).1 hc, traced_zero]

end Langlands.TraceFormula.Ordinary.WeightedCharacter
