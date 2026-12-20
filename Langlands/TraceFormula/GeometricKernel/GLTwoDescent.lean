import Langlands.TraceFormula.GeometricKernel.Central
import Langlands.TraceFormula.GeometricKernel.Descent
import Langlands.TraceFormula.GeometricKernel.Diagonal
import Langlands.TraceFormula.GeometricKernel.GLTwoCutoff

/-! # Descent and the radical average for the Borel subtraction on `GL₂` -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- Application of the local kernel and cutoff criteria to the standard
Borel of the split group over the rationals. -/
def DescentStatement : Prop :=
  CentralAverageStatement → ParabolicDescentStatement → DiagonalDescentStatement →
    CutoffStatement →
  let N := AdelicSubgroupPoints.adelicPoints ℚ group radical
  let Λ := AdelicSubgroupPoints.rationalSubgroup ℚ group radical
  haveI : IsClosed (N : Set Points) := GeneralLinearBlockUnipotent.isClosed_adelicPoints ℚ
    (rfl : 1 + 1 = 2)
  let dq := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure ℚ group radical
  let H := RestrictionSplitCentre.canonicalRationalSubgroup ℚ group
  let X := LeftCosetSpace (borel.subgroupOf principal)
  IsProbabilityMeasure dq ∧
  ∀ f : Points → ℂ, Continuous f → HasCompactSupport f →
    let S := quotientSum borel N Λ (MulEquiv.refl Points) 1 (average f) Set.univ
    Continuous (Function.uncurry (groupKernel f)) ∧ Continuous (Function.uncurry (borelKernel f)) ∧
    (∀ x y : Points,
      HasSum (fun g : principal => average f (x⁻¹ * g.val * y)) (groupKernel f x y) ∧
      (∀ n : N, HasSum (fun p : borel => average f (x⁻¹ * p.val * (n.val * y)))
        (S x y (LeftCosetSpace.mk Λ n))) ∧
      Integrable (S x y) dq ∧ borelKernel f x y = ∫ q, S x y q ∂dq) ∧
    ∀ t : ℝ,
      (∀ r : X → principal, (∀ c, LeftCosetSpace.mk (borel.subgroupOf principal) (r c) = c) →
        ∀ x, HasSum (fun c => let y := (r c).val * x
                              cutoff t y * borelKernel f y y)
          (parabolicDiagonal principal borel (cutoff t) (borelKernel f) x)) ∧
      ArthurTruncation.IsLocallyBoundedInvariant H (diagonal t f) ∧
      Measurable (quotientDiagonal t f) ∧
      ∀ x : Points, quotientDiagonal t f (LeftCosetSpace.mk H x) = diagonal t f x

end Langlands.TraceFormula.GeometricKernel.GLTwo
