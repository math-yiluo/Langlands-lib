import Langlands.TraceFormula.GeometricKernel.GLTwoTwist
import Langlands.TraceFormula.CompactSmoothAdelicGLTest

/-! # Integrability after Borel subtraction on split GL₂ over ℚ -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- Descent, boundedness and absolute integrability at every fixed truncation
parameter for the identity and the pinned inverse transpose. -/
def ApplicationStatement : Prop :=
  let Z := RestrictionSplitCentre.canonicalSubgroup ℚ group
  let H := RestrictionSplitCentre.canonicalRationalSubgroup ℚ group
  let vol := RestrictionSplitCentre.canonicalMeasure ℚ group
  Endoscopy.Truncation.IsPinned pinned ∧ pinned ≠ Iso.refl group ∧
  ∀ φ : CompactSmoothAdelicGLTest ℚ 2,
    let f := φ.val ∘ GeneralLinearGroupPoints.adelicHomeomorph ℚ 2
    ∀ t : ℝ,
      twistedQuotientDiagonal (Iso.refl group) 1 f t = quotientDiagonal t f ∧
      Integrable (quotientDiagonal t f) vol ∧
      ∀ θ : group ≅ group, θ = Iso.refl group ∨ θ = pinned →
        ∀ ω : Points →* Circle, Continuous ω → (∀ g ∈ principal, ω g = 1) → (∀ z ∈ Z, ω z = 1) →
          Measurable (twistedQuotientDiagonal θ ω f t) ∧
          (∀ x, twistedQuotientDiagonal θ ω f t (LeftCosetSpace.mk H x) =
            twistedDiagonal θ ω f t x) ∧
          (∃ B : ℝ, ∀ x, ‖twistedDiagonal θ ω f t x‖ ≤ B) ∧
          Integrable (twistedQuotientDiagonal θ ω f t) vol

end Langlands.TraceFormula.GeometricKernel.GLTwo
