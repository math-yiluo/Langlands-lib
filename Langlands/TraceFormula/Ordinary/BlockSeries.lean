import Langlands.TraceFormula.Ordinary.BlockRestriction

/-! # Compressed local operators in the centrally translated series -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.TestBlocks

open CentralFibre

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N : S.Levi} {A : SectionFamily.{v,w} C N}
  {W : A.LocalWeights} {D : OutsideData C} {f : L.Tests N}
  (T : TestBlocks W D f) (V : A.SphericalWeights)

/-- Start from the global weights, then replace the spherical weights by
sums of the compressed local pieces. -/
def compressed : SectionFamily.{v,w} C N :=
  (A.reweight V).reweight (A.splitWeights T.weights D)

/-- The projections may vary with the intermediate Levi. -/
theorem pairing (M : S.Levi) (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h) :
    (A.system.atLevel M h σ.val η).pairing f (A.splitWeights T.weights D M h σ η) =
      (A.system.atLevel M h σ.val η).pairing f (A.splitWeights W D M h σ η) := by
  unfold splitWeights
  erw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  unfold IntertwiningData.piece
  split
  · rename_i i
    split
    · rename_i k
      erw [map_smul, map_smul]
      exact congrArg (D.ratio M K σ (D.parameter i (L.restrictTwist i k η)) • ·)
        (congrFun (T.localTrace i k σ) η)
    · rfl
  · rfl

variable {V} (he : (A.reweight V).AgreeOnFixed (A.splitWeights W D))

include he in
theorem trace (M : S.Levi) (h : M ≤ N) (π : (C.component M).unrestricted t) :
    ∀ᵐ η ∂P.axis h, (((T.compressed V).family M h).op π η).trace ((L.atLevi N).lift f) =
      (((A.reweight V).family M h).op π η).trace ((L.atLevi N).lift f) := by
  filter_upwards [trace_reweight he f M h π] with η hη
  refine Eq.trans ?_ hη
  by_cases e : π.val ∈ (C.component M).support t ∧ (C.level M).Unramified π.val
  · let σ : C.Spherical M := ⟨⟨π.val, e.1⟩, e.2⟩
    change (A.system.atLevel M h σ.val η).pairing f
      ((T.compressed V).weight M h ⟨σ.val.val, σ.val.property.1⟩ η) =
      (A.system.atLevel M h σ.val η).pairing f
        (((A.reweight V).reweight (A.splitWeights W D)).weight M h ⟨σ.val.val, σ.val.property.1⟩ η)
    let p := (A.system.atLevel M h σ.val η).pairing f
    exact (congrArg p ((A.reweight V).reweight_apply (A.splitWeights T.weights D) M h σ η)).trans
      ((T.pairing M h σ η).trans
        (congrArg p ((A.reweight V).reweight_apply (A.splitWeights W D) M h σ η)).symm)
  · rw [WeightedOperators.trace_apply, WeightedOperators.trace_apply]
    apply congrArg operatorTrace
    change (T.compressed V).weight M h π η ∘L _ =
      ((A.reweight V).reweight (A.splitWeights W D)).weight M h π η ∘L _
    have off (U : A.SphericalWeights) :
        ((A.reweight V).reweight U).weight M h π η = (A.reweight V).weight M h π η := by
      simp only [reweight, dite_eq_right e]
      rfl
    exact congrArg (fun R => R ∘L ((A.family M h).op π η).action ((L.atLevi N).lift f))
      ((off (A.splitWeights T.weights D)).trans (off (A.splitWeights W D)).symm)

include he in
theorem contribution (M : S.Levi) (h : M ≤ N) (π : (C.component M).unrestricted t) :
    ((T.compressed V).family M h).contribution (P.axis h) ((L.atLevi N).lift f) π =
      ((A.reweight V).family M h).contribution (P.axis h) ((L.atLevi N).lift f) π := by
  apply integral_congr_ae
  filter_upwards [T.trace he M h π] with η hη
  exact congrArg ((C.component M).data.aDisc π.val * ·) hη

include he in
theorem series (M : S.Levi) (z : kernel (B.group N).A.Z) :
    (T.compressed V).system.series M (InductionSystem.translate z ((L.atLevi N).lift f)) =
      (A.reweight V).system.series M (InductionSystem.translate z ((L.atLevi N).lift f)) := by
  unfold InductionSystem.series
  split
  · rename_i h
    apply tsum_congr
    intro π
    unfold InductionSystem.translate
    rw [CentralInduction.contribution_translate, CentralInduction.contribution_translate]
    exact congrArg (fun c : ℂ => (((A.family M h).centre.characterOf π z : ℂ)⁻¹) * c)
      (T.contribution he M h π)
  · rfl

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.TestBlocks
