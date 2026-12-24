import Langlands.TraceFormula.Ordinary.CommonCentre
import Langlands.TraceFormula.Ordinary.InducingSections
import Langlands.TraceFormula.Ordinary.InductionSystem
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # Induction systems from sections on norm-one groups -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open MeasureTheory Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

open CentralFibre

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  GlobalInput.measurable GlobalInput.borel GlobalInput.prob DiscreteComponent.haar
  CentralDatum.invariant

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} (C : GlobalLabels.{w} P t) (N : S.Levi)

/-- Section models on the full discrete support, with the weight operators
and trace-class property for norm-one Hecke tests. -/
structure SectionFamily where
  principal : (B.group N).Γ ≤ (B.group N).A.principal
  model : ∀ M (h : M ≤ N) (π : (C.component M).unrestricted t), L.RelativeTwists h →
    InducingSections.{v,0} (mapNormOne F _ _ (B.between h)).toMonoidHom π.val
  weight : ∀ M h π η, (model M h π η).E →L[ℂ] (model M h π η).E
  traceClass : ∀ M h π η (g : (B.group N).A.D.normOne),
    IsTraceClass ((model M h π η).action (C.component N).dg g.val)

namespace SectionFamily

variable {C N} (A : SectionFamily.{v,w} C N) (M : S.Levi) (h : M ≤ N)

/-- The inducing action on the original tests, before central averaging. -/
def family : CentralInduction.{v,w} (B.group N) (C.component M) t (L.RelativeTwists h) where
  centre := C.centralRestriction N M A.principal
  op π η :=
    { space := (A.model M h π η).E
      action := ((A.model M h π η).action (C.component N).dg).comp (B.group N).A.D.normOne.subtype
      weight := A.weight M h π η
      traceClass := A.traceClass M h π η }
  translate π η z g := by
    let m := (C.centralRestriction N M A.principal).pull z
    exact (A.model M h π η).action_translate (C.component N).dg z
      ((B.group N).A.central_kernel z.property) m.val
      (Subtype.ext (C.map_centralRestriction N M A.principal h z)) _
      (π.val.has_centralCharacter (C.component M).A.central_kernel m) g.val

/-- Assemble all the parabolic terms at a given ambient Levi. -/
def system : InductionSystem.{v,w} C N where
  family := A.family

variable (σ : (C.component M).support t) (η : L.RelativeTwists h)

/-- The section model at a label selected by central projection. -/
abbrev selected := A.model M h ⟨σ.val, σ.property.1⟩ η

theorem selected_central (z : kernel (B.group N).A.Z) (v : (A.selected M h σ η).E) :
    (A.selected M h σ η).ρ z.val v = ((B.group N).A.onKernel z : ℂ) • v := by
  let R := C.centralRestriction N M A.principal
  refine (A.selected M h σ η).central _ ((B.group N).A.central_kernel z.property)
    (R.pull z).val (Subtype.ext (C.map_centralRestriction N M A.principal h z)) _ ?_ v
  rw [← R.character z]
  exact σ.property.2 (R.pull z)

/-- The image of the level operator is fixed outside the specified places. -/
theorem fixed (f : L.Tests N) (k : (L.atLevi N).K) (v : (A.selected M h σ η).E) :
    (A.selected M h σ η).ρ ((L.atLevi N).outsideInclusion k)
      ((A.system.atLevel M h σ η).action f v) = (A.system.atLevel M h σ η).action f v := by
  have hq : ∃ (_ : MeasurableSpace (LeftQuotient (kernel (B.group N).A.Z)))
      (dq : Measure (LeftQuotient (kernel (B.group N).A.Z))),
      IsCompatible (kernel (B.group N).A.Z) (C.component N).dg (B.group N).A.dz dq := by
    rw [← C.central N]
    exact ⟨(C.component N).quotientMeasurable, (C.component N).dbar, (C.component N).compatible⟩
  obtain ⟨inst, dq, hdq⟩ := hq
  exact (A.selected M h σ η).fixed (C.component N).dg (B.group N).A.dz (B.group N).A.onKernel
    (B.group N).A.central_kernel (A.selected_central M h σ η) hdq ((L.atLevi N).lift f).val
    _ ((L.atLevi N).project_lift_left f k) v

end SectionFamily

end Langlands.TraceFormula.Ordinary.LeviInputs.Level
