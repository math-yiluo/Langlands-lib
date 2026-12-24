import Langlands.TraceFormula.Ordinary.SectionExpansion

/-! # Comparing weights on the outside fixed subspace -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

open CentralFibre

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N : S.Levi} (A : SectionFamily.{v,w} C N)

/-- Alternative weights for the selected unramified representations. -/
abbrev SphericalWeights := ∀ (M : S.Levi) (h : M ≤ N) (σ : C.Spherical M)
  (η : L.RelativeTwists h), (A.selected M h σ.val η).E →L[ℂ] (A.selected M h σ.val η).E

/-- Keep the original weight on every other label. -/
def reweight (W : A.SphericalWeights) : SectionFamily.{v,w} C N :=
  { A with
    weight := fun M h π η =>
      if e : π.val ∈ (C.component M).support t ∧ (C.level M).Unramified π.val then
        W M h ⟨⟨π.val, e.1⟩, e.2⟩ η
      else A.weight M h π η }

variable (W : A.SphericalWeights)

theorem reweight_apply (M : S.Levi) (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h) :
    (A.reweight W).weight M h ⟨σ.val.val, σ.val.property.1⟩ η = W M h σ η := by
  simp only [reweight, dite_eq_left (And.intro σ.val.property σ.property)]
  rfl

/-- Only the values of the weights on outside fixed vectors need agree. -/
def AgreeOnFixed : Prop := ∀ M h (σ : C.Spherical M), ∀ᵐ η ∂P.axis h,
  ∀ y : (A.selected M h σ.val η).E,
    (∀ k, (A.selected M h σ.val η).ρ ((L.atLevi N).outsideInclusion k) y = y) →
      W M h σ η y = A.weight M h ⟨σ.val.val, σ.val.property.1⟩ η y

variable {A W} (he : A.AgreeOnFixed W) (f : L.Tests N)

include he in
theorem trace_reweight (M : S.Levi) (h : M ≤ N) (π : (C.component M).unrestricted t) :
    ∀ᵐ η ∂P.axis h, (((A.reweight W).family M h).op π η).trace ((L.atLevi N).lift f) =
      ((A.family M h).op π η).trace ((L.atLevi N).lift f) := by
  by_cases e : π.val ∈ (C.component M).support t ∧ (C.level M).Unramified π.val
  · let σ : C.Spherical M := ⟨⟨π.val, e.1⟩, e.2⟩
    filter_upwards [he M h σ] with η hη
    rw [WeightedOperators.trace_apply, WeightedOperators.trace_apply]
    apply congrArg operatorTrace
    apply ContinuousLinearMap.ext
    intro v
    change (A.reweight W).weight M h ⟨σ.val.val, σ.val.property.1⟩ η
      ((A.system.atLevel M h σ.val η).action f v) = _
    rw [A.reweight_apply W M h σ η]
    exact hη _ (fun k => A.fixed M h σ.val η f k v)
  · filter_upwards with η
    rw [WeightedOperators.trace_apply, WeightedOperators.trace_apply]
    apply congrArg operatorTrace
    change (A.reweight W).weight M h π η ∘L _ = A.weight M h π η ∘L _
    rw [show (A.reweight W).weight M h π η = A.weight M h π η by
      simp only [reweight, dite_eq_right e]
      rfl]
    rfl

include he in
theorem series_reweight (M : S.Levi) (z : kernel (B.group N).A.Z) :
    (A.reweight W).system.series M (InductionSystem.translate z ((L.atLevi N).lift f)) =
      A.system.series M (InductionSystem.translate z ((L.atLevi N).lift f)) := by
  unfold InductionSystem.series
  split
  · rename_i h
    apply tsum_congr
    intro π
    unfold InductionSystem.translate
    rw [CentralInduction.contribution_translate, CentralInduction.contribution_translate]
    apply congrArg (fun c : ℂ => (((A.family M h).centre.characterOf π z : ℂ)⁻¹) * c)
    apply integral_congr_ae
    filter_upwards [trace_reweight he f M h π] with η hη
    exact congrArg ((C.component M).data.aDisc π.val * ·) hη
  · rfl

include he in
theorem absolute_reweight (M : S.Levi) (h : M ≤ N)
    (hs : Summable fun π : (C.component M).unrestricted t =>
      ∫ η, ‖(C.component M).data.aDisc π.val *
        ((A.family M h).op π η).trace ((L.atLevi N).lift f)‖ ∂P.axis h) :
    Summable fun π : (C.component M).unrestricted t =>
      ∫ η, ‖(C.component M).data.aDisc π.val *
        (((A.reweight W).family M h).op π η).trace ((L.atLevi N).lift f)‖ ∂P.axis h := by
  apply hs.congr
  intro π
  apply integral_congr_ae
  filter_upwards [trace_reweight he f M h π] with η hη
  rw [hη]

variable (A) (U : A.LocalWeights) (D : OutsideData C)

/-- The extension supplied by the normalized operators and outside ratios. -/
def splitWeights : A.SphericalWeights := fun M h σ η =>
  ∑ K, (A.intertwining U M h).piece D σ η K

/-- These extended weights give the splitting needed in the comparison.
Agreement on the fixed subspace is needed separately to transfer the formula. -/
theorem reweight_split (M : S.Levi) (h : M ≤ N) (σ : C.Spherical M) :
    ∀ᵐ η ∂P.axis h, (A.reweight (A.splitWeights U D)).weight M h ⟨σ.val.val, σ.val.property.1⟩ η =
      ∑ K, ((A.reweight (A.splitWeights U D)).intertwining U M h).piece D σ η K :=
  Filter.Eventually.of_forall fun η => A.reweight_apply (A.splitWeights U D) M h σ η

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
