import Langlands.TraceFormula.Ordinary.IntertwiningExpansion

/-! # Absolute convergence on the full relative axis after central projection -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.IntertwiningComparison

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {W : L.CharacterData.{0,v}}
  {N : S.Levi} {f : L.Tests N} (T : IntertwiningComparison D W f) (M : S.Levi) (h : M ≤ N)

/-- Sum of the absolute integrals of the individual splitting terms. -/
def majorant (σ : C.Spherical M) : ℝ :=
  ∑ K, ∫ η, ‖(T.model M h).pieceTerm D f σ K η‖ ∂P.axis h

theorem summable_piece (K : S.Levi) :
    Summable (fun σ => ∫ η, ‖(T.model M h).pieceTerm D f σ K η‖ ∂P.axis h) := by
  by_cases i : M ≤ K
  · by_cases k : K ≤ N
    · simp only [IntertwiningData.pieceTerm, dite_eq_left i, dite_eq_left k]
      rcases T.support M K i k with hs | hs
      · apply summable_of_ne_finset_zero (s := hs.toFinset)
        intro σ hσ
        have hz : ∀ η, ((T.model M h).induced σ.val η).action f = 0 := by
          simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_exists, not_not] using hσ
        apply integral_eq_zero_of_ae
        filter_upwards with η
        unfold OutsideData.fullTerm IntertwiningData.localTrace
        change ‖_ * Langlands.Analysis.OperatorIdeals.operatorTrace
          (_ ∘L ((T.model M h).induced σ.val η).action f)‖ = 0
        rw [hz, ContinuousLinearMap.comp_zero, Langlands.Analysis.OperatorIdeals.operatorTrace_zero,
          mul_zero, norm_zero]
      · exact hs.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
          (fun σ => (T.bounds M K i k σ).integral_norm_le T.pairing)
    · simp [IntertwiningData.pieceTerm, k]
  · simp [IntertwiningData.pieceTerm, i]

theorem summable_majorant : Summable (T.majorant M h) :=
  summable_sum (s := Finset.univ) (fun K _ => T.summable_piece M h K)

theorem spherical_bound (σ : C.Spherical M) :
    Integrable ((T.model M h).globalTerm f σ.val) (P.axis h) ∧
    (∫ η, ‖(T.model M h).globalTerm f σ.val η‖ ∂P.axis h) ≤ T.majorant M h σ := by
  let g := (T.model M h).pieceTerm D f σ
  have hg (K : S.Levi) : Integrable (g K) (P.axis h) :=
    (T.model M h).integrable_piece D f
      (fun K i k τ => (T.bounds M K i k τ).integrable T.pairing) σ K
  have he : (T.model M h).globalTerm f σ.val =ᵐ[P.axis h] fun η => ∑ K, g K η :=
    (T.split M h σ).mono fun η hs => (T.model M h).trace_split D f σ η hs
  have hi : Integrable (fun η => ∑ K, g K η) (P.axis h) :=
    integrable_finsetSum _ (fun K _ => hg K)
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae (he.mono fun _ e => congrArg norm e)]
  calc
    _ ≤ ∫ η, ∑ K, ‖g K η‖ ∂P.axis h := integral_mono hi.norm
      (integrable_finsetSum _ (fun K _ => (hg K).norm)) (fun _ => norm_sum_le _ _)
    _ = _ := integral_finsetSum _ (fun K _ => (hg K).norm)

theorem ramified_ae (σ : (C.component M).support t) (hr : ¬ (C.level M).Unramified σ.val) :
    (T.model M h).globalTerm f σ =ᵐ[P.axis h] 0 := by
  filter_upwards [T.ramified M h σ hr] with η hη
  rw [IntertwiningData.globalTerm, WeightedOperators.trace_zero_of_action _ _ hη,
    mul_zero, Pi.zero_apply]

theorem integrable_globalTerm (σ : (C.component M).support t) :
    Integrable ((T.model M h).globalTerm f σ) (P.axis h) := by
  by_cases e : (C.level M).Unramified σ.val
  · exact (T.spherical_bound M h ⟨σ, e⟩).1
  · rw [integrable_congr (T.ramified_ae M h σ e)]
    exact integrable_zero _ _ _

/-- Absolute convergence of the projected series before integration along
any intermediate Levi. -/
theorem absolute_globalTerm :
    Summable (fun σ => ∫ η, ‖(T.model M h).globalTerm f σ η‖ ∂P.axis h) := by
  have hs : Summable (fun σ : C.Spherical M => ∫ η,
      ‖(T.model M h).globalTerm f σ.val η‖ ∂P.axis h) :=
    (T.summable_majorant M h).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun σ => (T.spherical_bound M h σ).2)
  refine ((hasSum_subtype_iff_of_support_subset (f := fun σ => ∫ η,
    ‖(T.model M h).globalTerm f σ η‖ ∂P.axis h)
    (s := {σ : (C.component M).support t | (C.level M).Unramified σ.val}) ?_).mp hs.hasSum).summable
  intro σ hσ
  by_contra hr
  apply hσ
  apply integral_eq_zero_of_ae
  filter_upwards [T.ramified_ae M h σ hr] with η hη
  rw [hη, Pi.zero_apply, norm_zero, Pi.zero_apply]

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.IntertwiningComparison
