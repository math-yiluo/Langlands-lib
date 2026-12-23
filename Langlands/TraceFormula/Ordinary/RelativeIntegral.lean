import Langlands.TraceFormula.Ordinary.RelativeAxes
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integration in stages for a split spectral summand -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

open MeasureTheory Langlands.GMFamily
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

open OutsideEstimate

namespace RelativeAxes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V W : Submodule ℝ E}

theorem project_join (h : V ≤ U) (k : W ≤ V) (x : ↥(U ⊓ Vᗮ)) (y : ↥(V ⊓ Wᗮ)) :
    (U ⊓ Vᗮ : Submodule ℝ E).orthogonalProjectionOnto (join h k (x, y)).val = x := by
  have hy : y.val ∈ (U ⊓ Vᗮ : Submodule ℝ E)ᗮ :=
    Submodule.orthogonal_le (show U ⊓ Vᗮ ≤ Vᗮ from inf_le_right)
      (V.le_orthogonal_orthogonal y.property.1)
  rw [join_apply, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hy, add_zero]

/-- The coefficient from the first part of the relative axis still admits
a polynomially weighted integral on the whole axis. -/
theorem estimate_project (h : V ≤ U) (k : W ≤ V) {r : ↥(U ⊓ Vᗮ) → ℂ}
    (hr : AnalyticEstimate r) :
    AnalyticEstimate (fun z : ↥(U ⊓ Wᗮ) =>
      r ((U ⊓ Vᗮ : Submodule ℝ E).orthogonalProjectionOnto z.val)) := by
  have hu : U ⊓ Vᗮ ≤ U ⊓ Wᗮ := inf_le_inf_left _ (Submodule.orthogonal_le k)
  have hv : V ⊓ Wᗮ ≤ U ⊓ Wᗮ := inf_le_inf_right _ h
  have hd : measureFactor (U ⊓ Vᗮ) (V ⊓ Wᗮ) (U ⊓ Wᗮ) ≠ 0 := by
    refine (measureFactor_ne_zero_iff hu hv).mpr
      ⟨V.orthogonal_disjoint.symm.mono inf_le_right inf_le_left, le_antisymm (sup_le hu hv) ?_⟩
    intro z hz
    obtain ⟨⟨x,y⟩, he⟩ := (join h k).surjective ⟨z, hz⟩
    have he' : x.val + y.val = z := congrArg Subtype.val he
    exact Submodule.mem_sup.mpr ⟨_, x.property, _, y.property, he'⟩
  have hc : AnalyticEstimate (fun _ : ↥(V ⊓ Wᗮ) => (1 : ℂ)) :=
    AnalyticEstimate.of_polynomial (C := 1) (d := 0) analyticOnNhd_const (by simp)
  simpa only [mul_one] using hr.project_mul hc hu hv hd

end RelativeAxes

namespace OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  normed inner finite measurable borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} (H : D.HeightPairing)
  {M K N : S.Levi} (h : M ≤ K) (k : K ≤ N)

include H in
theorem parameter_restrict (η : L.RelativeTwists (h.trans k)) :
    D.parameter h (L.restrictTwist h k η) =
      (D.a M ⊓ (D.a K)ᗮ : Submodule ℝ D.E).orthogonalProjectionOnto
        (D.parameter (h.trans k) η).val := by
  obtain ⟨⟨ξ, ψ⟩, rfl⟩ := (D.join h k).surjective η
  rw [restrict_join H, parameter_join]
  exact (RelativeAxes.project_join (D.antitone_a h) (D.antitone_a k)
    (D.parameter h ξ) (D.parameter k ψ)).symm

/-- The integrand before passing to the two separate relative axes.
`j` denotes the normalized trace, evaluated on the entire parameter. -/
def fullTerm (D : OutsideData C) (h : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)
    (j : L.RelativeTwists (h.trans k) → ℂ) (η : L.RelativeTwists (h.trans k)) : ℂ :=
  D.term h σ (L.restrictTwist h k η) * j η

variable (σ : C.Spherical M) (j : L.RelativeTwists (h.trans k) → ℂ)

include H in
theorem integrable_fullTerm (hm : StronglyMeasurable j)
    (hd : ∀ n : ℕ, ∃ A : ℝ, ∀ ξ, ‖j ξ‖ * (1 + ‖D.parameter (h.trans k) ξ‖) ^ n ≤ A) :
    Integrable (D.fullTerm h k σ j) (P.axis (h.trans k)) := by
  have := D.haar (h.trans k)
  have hr := RelativeAxes.estimate_project (D.antitone_a h) (D.antitone_a k) (D.estimate h σ)
  have hi := hr.integrable_mul ((P.axis (h.trans k)).map (D.parameter (h.trans k)))
    (hm.comp_measurable (D.parameter (h.trans k)).symm.measurable).aestronglyMeasurable (by
      intro n
      obtain ⟨A, hA⟩ := hd n
      exact ⟨A, fun z => by simpa using hA ((D.parameter (h.trans k)).symm z)⟩)
  have hj := hi.comp_measurable (D.parameter (h.trans k)).measurable
  unfold fullTerm
  simpa only [term, parameter_restrict H, Function.comp_def,
    MeasurableEquiv.symm_apply_apply, mul_assoc] using
      hj.const_mul ((C.component M).data.aDisc σ.val.val)

variable (hn : D.NormalizedAxes)
  (hi : Integrable (D.fullTerm h k σ j) (P.axis (h.trans k)))

include H in
theorem fullTerm_join (ξ : L.RelativeTwists h) (ψ : L.RelativeTwists k) :
    D.fullTerm h k σ j (D.join h k (ξ, ψ)) = D.term h σ ξ * j (D.join h k (ξ, ψ)) := by
  rw [fullTerm, restrict_join H]

include H hn hi in
theorem integral_fullTerm :
    ∫ η, D.fullTerm h k σ j η ∂P.axis (h.trans k) =
      ∫ ξ, D.term h σ ξ * (∫ ψ, j (D.join h k (ξ, ψ)) ∂P.axis k) ∂P.axis h := by
  have := D.axis_sFinite hn k
  have hp := D.measurePreserving_join hn h k
  have := D.axis_sFinite hn h
  rw [← hp.integral_comp' (D.fullTerm h k σ j)]
  refine (integral_prod _ (hp.integrable_comp_of_integrable hi)).trans ?_
  simp only [Function.comp_apply, fullTerm_join H, integral_const_mul]

include H hn hi in
theorem integrable_fibre :
    Integrable (fun ξ => D.term h σ ξ *
      (∫ ψ, j (D.join h k (ξ, ψ)) ∂P.axis k)) (P.axis h) := by
  have := D.axis_sFinite hn k
  have hp := D.measurePreserving_join hn h k
  simpa only [Function.comp_def, fullTerm_join H, integral_const_mul] using
    (hp.integrable_comp_of_integrable hi).integral_prod_left

include H hn hi in
theorem integral_norm_fibre_le :
    (∫ ξ, ‖D.term h σ ξ * (∫ ψ, j (D.join h k (ξ, ψ)) ∂P.axis k)‖ ∂P.axis h) ≤
      ∫ η, ‖D.fullTerm h k σ j η‖ ∂P.axis (h.trans k) := by
  have := D.axis_sFinite hn k
  have hp := D.measurePreserving_join hn h k
  have hc := hp.integrable_comp_of_integrable hi
  have := D.axis_sFinite hn h
  rw [← hp.integral_comp' (fun η => ‖D.fullTerm h k σ j η‖)]
  refine le_of_le_of_eq ?_ (integral_prod _ hc.norm).symm
  apply integral_mono (integrable_fibre H h k σ j hn hi).norm hc.integral_norm_prod_left
  intro ξ
  simp only [Function.comp_apply, fullTerm_join H, ← integral_const_mul]
  exact norm_integral_le_integral_norm _

end OutsideData
end Langlands.TraceFormula.Ordinary.LeviInputs.Level
