import Langlands.TraceFormula.Ordinary.DiscreteAt
import Langlands.Analysis.OperatorTraceProof

/-! # Linearity of the ordinary discrete distribution -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

universe u v w

section

variable {H : Type u} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    (M : UnitaryModel.{u,v} H) (π : UnitaryClass.{u,v} H)
    (dg : Measure H) [IsFiniteMeasureOnCompacts dg] (f g : C_c(H, ℂ))

namespace UnitaryModel

omit [SecondCountableTopology H] in
theorem integrable_act (x : M.P.space) : Integrable (fun y => f y • M.act y x) dg := by
  have hc : Continuous (fun y => M.act y x) := (M.continuous x.val).subtype_mk _
  exact (f.continuous.smul hc).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right

theorem integrated_add : M.integrated dg (f + g) = M.integrated dg f + M.integrated dg g := by
  apply ContinuousLinearMap.ext
  intro x
  rw [add_apply, integrated_apply, integrated_apply, integrated_apply,
    ← integral_add (M.integrable_act dg f x) (M.integrable_act dg g x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => add_smul (f y) (g y) (M.act y x))

theorem integrated_smul (c : ℂ) : M.integrated dg (c • f) = c • M.integrated dg f := by
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, integrated_apply, integrated_apply, ← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_smul c (f y) (M.act y x))

end UnitaryModel

theorem UnitaryClass.character_add (hf : π.Traceable dg f) (hg : π.Traceable dg g) :
    π.character dg (f + g) = π.character dg f + π.character dg g := by
  unfold character
  rw [UnitaryModel.integrated_add, operatorTrace_add _ _ hf hg]

theorem UnitaryClass.character_smul (c : ℂ) (hf : π.Traceable dg f) :
    π.character dg (c • f) = c * π.character dg f := by
  unfold character
  rw [UnitaryModel.integrated_smul, operatorTrace_smul _ _ hf]

end

open Langlands.Stabilization.Geometric

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteComponent.haar componentAffineHom

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    (D : DiscreteSystem.{w} G) (L : D.Level) (t : ℝ)

namespace DiscreteSystem.Level

variable {D} {t} {f g : L.Tests}

theorem value_add (π : D.Support t) (hf : L.Estimated t f) (hg : L.Estimated t g) :
    L.value (D.tag π) (f + g) = L.value (D.tag π) f + L.value (D.tag π) g := by
  unfold value
  rw [Pi.add_apply, map_add, Submodule.coe_add]
  exact π.2.val.character_add (D.component π.1).dg _ _
    ((D.component π.1).traceable t _ (hf π.1) π.2)
    ((D.component π.1).traceable t _ (hg π.1) π.2)

theorem value_smul (π : D.Support t) (c : ℂ) (hf : L.Estimated t f) :
    L.value (D.tag π) (c • f) = c * L.value (D.tag π) f := by
  unfold value
  rw [Pi.smul_apply, map_smul, Submodule.coe_smul_of_tower]
  exact π.2.val.character_smul (D.component π.1).dg _ c
    ((D.component π.1).traceable t _ (hf π.1) π.2)

end DiscreteSystem.Level

theorem discreteAt_add (f g : L.Tests) (hf : L.Estimated t f) (hg : L.Estimated t g)
    (hs : L.Estimated t (f + g)) :
    discreteAt D L t (f + g) = discreteAt D L t f + discreteAt D L t g := by
  refine (discreteAt_expansion D L t _ hs).unique ?_
  refine ((discreteAt_expansion D L t _ hf).add
    (discreteAt_expansion D L t _ hg)).congr_fun fun π => ?_
  rw [L.value_add π hf hg, mul_add]

theorem discreteAt_smul (c : ℂ) (f : L.Tests) (hf : L.Estimated t f)
    (hs : L.Estimated t (c • f)) :
    discreteAt D L t (c • f) = c * discreteAt D L t f := by
  refine (discreteAt_expansion D L t _ hs).unique ?_
  refine ((discreteAt_expansion D L t _ hf).mul_left c).congr_fun fun π => ?_
  rw [L.value_smul π c hf, mul_left_comm]

/-- The linear form at a level where the translate estimates hold throughout. -/
def discreteAtLinear (he : ∀ f, L.Estimated t f) : L.Tests →ₗ[ℂ] ℂ where
  toFun := discreteAt D L t
  map_add' f g := discreteAt_add D L t f g (he f) (he g) (he _)
  map_smul' c f := discreteAt_smul D L t c f (he f) (he _)

@[simp] theorem discreteAtLinear_apply (he : ∀ f, L.Estimated t f) (f : L.Tests) :
    discreteAtLinear D L t he f = discreteAt D L t f := rfl

end Langlands.TraceFormula.Ordinary
