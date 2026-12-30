import Langlands.TraceFormula.Ordinary.CommonSectionRange
import Langlands.TraceFormula.Ordinary.SectionNorm

/-! # A common compact picture from the section height formula -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

open MeasureTheory Langlands.Global.AdelicGroupPoints
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M : S.Levi}
  (A : SectionFamily.{v,w} C N) (h : M ≤ N) (π : (C.component M).unrestricted t)

local notation "H" => normOneSubgroup F (GlobalInput.G (LeviInputs.group B N))
local notation "R" => A.model M h π

/-- In the realization by functions on the ambient group, insert the
imaginary character of the relative height. -/
def twistEval (H₀ : C(H, L.relativeHeights h)) (η : L.RelativeTwists h) :
    (R 1).sections →ₗ[ℂ] (H → π.val.model.P.space) where
  toFun s x := (η (H₀ x) : ℂ) • (R 1).eval s x
  map_add' s t := by funext x; simp only [map_add, Pi.add_apply, smul_add]
  map_smul' z s := by
    funext x
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The norm and height laws on the spaces of section functions. -/
structure HeightModel where
  dk : Measure H
  [finite : IsFiniteMeasure dk]
  support : ∀ᵐ x ∂dk, x ∈ (B.group N).A.D.compactPoints
  norm : ∀ η, (R η).SectionNorm dk
  height : C(H, L.relativeHeights h)
  onCompact : ∀ x ∈ (B.group N).A.D.compactPoints, height x = 1
  image : ∀ η, (A.twistEval h π height η).range = (R η).eval.range

namespace HeightModel

variable {A h π} (X : A.HeightModel h π) (η : L.RelativeTwists h)

theorem twist_injective : Function.Injective (A.twistEval h π X.height η) := by
  intro x y he
  apply (R 1).injective
  funext g
  exact smul_right_injective _ (Circle.coe_ne_zero (η (X.height g))) (congrFun he g)

/-- Equality of the images of the two injective evaluation maps gives the
linear change of sections. -/
def twist : (R 1).sections ≃ₗ[ℂ] (R η).sections :=
  (LinearEquiv.ofInjective _ (X.twist_injective η)).trans
    ((LinearEquiv.ofEq _ _ (X.image η)).trans
      (LinearEquiv.ofInjective _ (R η).injective).symm)

theorem eval_twist (x : (R 1).sections) (g : H) :
    (R η).eval (X.twist η x) g = (η (X.height g) : ℂ) • (R 1).eval x g := by
  simp only [twist, LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply]
  rfl

theorem compact_twist (x : (R 1).sections) (g : H) (hg : g ∈ (B.group N).A.D.compactPoints) :
    (R η).eval (X.twist η x) g = (R 1).eval x g := by
  rw [X.eval_twist, X.onCompact g hg, map_one, Circle.coe_one, one_smul]

theorem norm_twist (x : (R 1).sections) : ‖(X.twist η x).val‖ = ‖x.val‖ :=
  (X.norm η).norm_eq (X.norm 1) _ _ (X.support.mono (X.compact_twist η x))

/-- Extend the change of sections by density in the two Hilbert spaces. -/
def unitary : (R 1).E ≃ₗᵢ[ℂ] (R η).E :=
  (X.twist η).extendOfIsometry (R 1).sections.subtype (R η).sections.subtype
    (R 1).dense.denseRange_val (R η).dense.denseRange_val (X.norm_twist η)

theorem unitary_apply (x : (R 1).sections) : X.unitary η x.val = (X.twist η x).val :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _

def picture : A.CommonPicture h π where
  base := 1
  identify ξ := (X.unitary ξ).symm
  transfer ξ y := by
    obtain ⟨x,rfl⟩ := (X.twist ξ).surjective y
    refine ⟨x, ?_, fun g hg => (X.compact_twist ξ x g hg).symm⟩
    rw [← X.unitary_apply, LinearIsometryEquiv.symm_apply_apply]

include X

theorem separable : TopologicalSpace.SeparableSpace (R 1).E := by
  have := X.finite
  exact (X.norm 1).separable

theorem determined (x : (R η).sections)
    (hx : ∀ g ∈ (B.group N).A.D.compactPoints, (R η).eval x g = 0) : x = 0 :=
  (X.norm η).determined X.support x hx

end HeightModel
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
