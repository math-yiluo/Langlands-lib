import Langlands.TraceFormula.GeometricKernel.GLTwoTwist
import Langlands.Global.AdelicGLSiegelShape

/-! # The full Borel radical integral on split GL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme AdelicGroupPoints

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- Arthur's two-term diagonal with the rational diagonal Levi and full
upper unitriangular integration, and its pinned counterpart. -/
def ArthurStatement : Prop :=
  let N := AdelicSubgroupPoints.adelicPoints ℚ group radical
  haveI : IsClosed (N : Set Points) := GeneralLinearBlockUnipotent.isClosed_adelicPoints ℚ
    (rfl : 1 + 1 = 2)
  let dn := AdelicSubgroupPoints.normalizedHaarMeasure ℚ group radical
  let M := Fin 2 → ℚˣ
  let m := fun a : M => (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).symm
    (AdelicGL.rational ℚ 2 (PrimitiveAdelicHeight.diagonalGL a))
  let Z := RestrictionSplitCentre.canonicalSubgroup ℚ group
  let X := LeftCosetSpace (borel.subgroupOf principal)
  ∀ f : Points → ℂ, Continuous f → HasCompactSupport f →
    let R := fun (x y : Points) (a : M) (n : N) => average f (x⁻¹ * m a * n.val * y)
    let K := fun x y => ∑' a : M, ∫ n, R x y a n ∂dn
    (∀ x y : Points,
      (∀ n, Summable (fun a => R x y a n)) ∧
      (∀ a, Integrable (R x y a) dn) ∧
      Summable (fun a => ∫ n, ‖R x y a n‖ ∂dn) ∧
      Integrable (fun n => ∑' a, R x y a n) dn ∧
      HasSum (fun a => ∫ n, R x y a n ∂dn) (borelKernel f x y) ∧
      borelKernel f x y = ∫ n, ∑' a, R x y a n ∂dn) ∧
    (∀ (t : ℝ) (x : Points), diagonal t f x = groupKernel f x x -
      ∑' c : X, let y := (c.out : principal).val * x
                cutoff t y * K y y) ∧
    ∀ θ : group ≅ group, θ = Iso.refl group ∨ θ = pinned →
    ∀ ω : Points →* Circle, Continuous ω → (∀ g ∈ principal, ω g = 1) → (∀ z ∈ Z, ω z = 1) →
    ∀ (t : ℝ) (x : Points), twistedDiagonal θ ω f t x = twistedGroupKernel θ ω f x x -
      ∑' c : X, let y := (c.out : principal).val * x
                cutoff t y * ((ω y : ℂ) * K y (adelicPointsIso ℚ θ y))

end Langlands.TraceFormula.GeometricKernel.GLTwo
