import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.TraceFormula.Ordinary.LevelDistribution
import Langlands.TraceFormula.Ordinary.WeightedTrace

/-! # Central projection of the induced global trace at a fixed radius -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary

open CentralFibre

universe v w

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  GlobalInput.measurable GlobalInput.borel GlobalInput.prob DiscreteComponent.haar

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (Y : GlobalInput F) (D : DiscreteComponent.{w} F G) (t : ℝ)

/-- The common norm-one central elements in the ambient and inducing
groups, written in the direction of restriction of the induced action. -/
structure CentralRestriction where
  pull : kernel Y.A.Z →* kernel D.A.Z
  continuous : Continuous pull
  onto : Function.Surjective pull
  rational : ∀ b : Y.Γ, pull b.val ∈ D.A.principal
  character : ∀ z, D.A.onKernel (pull z) = Y.A.onKernel z

/-- The inducing labels before central projection. -/
abbrev DiscreteComponent.unrestricted := D.data.family.support (D.data.atRadius t)

namespace CentralRestriction

variable {Y D t} (R : CentralRestriction Y D)

def characterOf (π : D.unrestricted t) : kernel Y.A.Z →* Circle :=
  (π.val.centralCharacter D.A.central_kernel).comp R.pull

theorem continuous_characterOf (π : D.unrestricted t) : Continuous (R.characterOf π) :=
  (π.val.continuous_centralCharacter D.A.central_kernel).comp R.continuous

theorem trivial_characterOf (π : D.unrestricted t) (b : Y.Γ) : R.characterOf π b.val = 1 :=
  D.data.family.centralCharacter_trivial (D.data.atRadius t) D.A.principal
    D.A.central_kernel D.trivialOn π ⟨_, R.rational b⟩

theorem characterOf_eq_iff (π : D.unrestricted t) :
    R.characterOf π = Y.A.onKernel ↔ π.val.HasCharacter D.A.onKernel := by
  rw [← π.val.centralCharacter_eq_iff D.A.central_kernel]
  constructor
  · intro he
    apply MonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := R.onto z
    exact congrArg (fun c : kernel Y.A.Z →* Circle => c x) he |>.trans (R.character x).symm
  · intro he
    apply MonoidHom.ext
    intro z
    rw [characterOf, MonoidHom.comp_apply, he, R.character]

def selected (t : ℝ) : D.support t ≃ {π : D.unrestricted t // R.characterOf π = Y.A.onKernel} where
  toFun π := ⟨⟨π, π.property.1⟩, (R.characterOf_eq_iff _).mpr π.property.2⟩
  invFun π := ⟨π.val, π.val.property, (R.characterOf_eq_iff _).mp π.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end CentralRestriction

variable {X : Type*} [MeasurableSpace X]

/-- Induced actions on unprojected norm-one tests. Central translation
acts by the inverse character of the inducing representation. -/
structure CentralInduction (X : Type*) where
  centre : CentralRestriction Y D
  op : D.unrestricted t → X → WeightedOperators.{v} Y.A.D.normOne
  translate : ∀ π x z g, (op π x).action (Y.A.D.centralTranslate Y.smooth Y.A.Z Y.A.central z g) =
    (centre.characterOf π z : ℂ)⁻¹ • (op π x).action g

namespace CentralInduction

variable {Y D t} (A : CentralInduction.{v,w} Y D t X) (dx : Measure X) (g : Y.A.D.normOne)

def contribution (π : D.unrestricted t) : ℂ :=
  ∫ x, D.data.aDisc π.val * (A.op π x).trace g ∂dx

def sum : ℂ := ∑' π, A.contribution dx g π

theorem contribution_translate (π : D.unrestricted t) (z : kernel Y.A.Z) :
    A.contribution dx (Y.A.D.centralTranslate Y.smooth Y.A.Z Y.A.central z g) π =
      (A.centre.characterOf π z : ℂ)⁻¹ * A.contribution dx g π := by
  unfold contribution
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [WeightedOperators.trace_apply, A.translate, ContinuousLinearMap.comp_smul,
    operatorTrace_smul _ _ ((A.op π x).traceClass_comp g),
    WeightedOperators.trace_apply, mul_left_comm]

/-- Integrate one inducing group's radius sum over the ambient quotient. -/
theorem project (hs : Summable (A.contribution dx g)) :
    Integrable (fun q : LeftQuotient Y.Γ =>
      A.sum dx (Y.A.D.centralTranslate Y.smooth Y.A.Z Y.A.central q.out g) *
        (Y.A.onKernel q.out : ℂ)) Y.dq ∧
    HasSum (fun π : D.support t => A.contribution dx g ⟨π, π.property.1⟩)
      (CentralProjection.average Y.Γ Y.dq Y.A.onKernel fun z =>
        A.sum dx (Y.A.D.centralTranslate Y.smooth Y.A.Z Y.A.central z g)) := by
  obtain ⟨hi, he⟩ := CentralProjection.average_eq_tsum Y.Γ Y.dq Y.A.onKernel
    A.centre.characterOf (A.contribution dx g) Y.right Y.A.continuous_onKernel Y.trivial
    A.centre.continuous_characterOf A.centre.trivial_characterOf hs.norm
    (fun z => A.sum dx (Y.A.D.centralTranslate Y.smooth Y.A.Z Y.A.central z g))
    (fun z => tsum_congr fun π => A.contribution_translate dx g π z)
  refine ⟨hi, ?_⟩
  rw [he]
  exact ((A.centre.selected t).hasSum_iff
    (f := fun π : {π : D.unrestricted t // A.centre.characterOf π = Y.A.onKernel} =>
      A.contribution dx g π.val)).mpr (hs.subtype _).hasSum

end CentralInduction
end Langlands.TraceFormula.Ordinary
