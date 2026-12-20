import Langlands.TraceFormula.GeometricKernel.GLTwoTwist
import Langlands.TraceFormula.GeometricKernel.GLTwoDescent

/-! # The nonidentity pinning and the two-variable comparison on split GL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme AdelicGroupPoints

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- The two twists preserve the ray and fix the radical pointwise. Their kernels
are obtained by changing the second argument of the ordinary ones, and their
signed sums descend with the same cutoff. -/
def PinnedStatement : Prop :=
  CentralAverageStatement → ParabolicDescentStatement → DiagonalDescentStatement →
    CutoffStatement → DescentStatement →
  let N := AdelicSubgroupPoints.adelicPoints ℚ group radical
  let Z := RestrictionSplitCentre.canonicalSubgroup ℚ group
  let H := RestrictionSplitCentre.canonicalRationalSubgroup ℚ group
  let X := LeftCosetSpace (borel.subgroupOf principal)
  Endoscopy.Truncation.IsPinned pinned ∧ pinned ≠ Iso.refl group ∧
  (∀ z ∈ Z, adelicPointsIso ℚ pinned z = z⁻¹) ∧
  (∀ (f : Points → ℂ) (t : ℝ), twistedDiagonal (Iso.refl group) 1 f t = diagonal t f ∧
    twistedQuotientDiagonal (Iso.refl group) 1 f t = quotientDiagonal t f) ∧
  ∀ θ : group ≅ group, θ = Iso.refl group ∨ θ = pinned →
    let τ := adelicPointsIso ℚ θ
    (∀ n : N, τ n.val = n.val) ∧ (∀ u, τ (ray u) = ray u) ∧
    (∀ C : Set Points, IsCompact C → ∃ D : Set Points, IsCompact D ∧ C ⊆ D ∧
      ∀ u x, InSiegel C u x → InSiegel D u (τ x)) ∧
    ∀ ω : Points →* Circle, Continuous ω → (∀ g ∈ principal, ω g = 1) → (∀ z ∈ Z, ω z = 1) →
    ∀ f : Points → ℂ, Continuous f → HasCompactSupport f →
      (∀ x y, twistedGroupKernel θ ω f x y = (ω y : ℂ) * groupKernel f x (τ y) ∧
        twistedBorelKernel θ ω f x y = (ω y : ℂ) * borelKernel f x (τ y)) ∧
      ∀ t : ℝ,
        (∀ r : X → principal, (∀ c, LeftCosetSpace.mk (borel.subgroupOf principal) (r c) = c) →
          ∀ x, HasSum (fun c => let y := (r c).val * x
                                cutoff t y * twistedBorelKernel θ ω f y y)
            (parabolicDiagonal principal borel (cutoff t) (twistedBorelKernel θ ω f) x)) ∧
        ArthurTruncation.IsLocallyBoundedInvariant H (twistedDiagonal θ ω f t) ∧
        Measurable (twistedQuotientDiagonal θ ω f t) ∧
        ∀ x, twistedQuotientDiagonal θ ω f t (LeftCosetSpace.mk H x) = twistedDiagonal θ ω f t x

end Langlands.TraceFormula.GeometricKernel.GLTwo
