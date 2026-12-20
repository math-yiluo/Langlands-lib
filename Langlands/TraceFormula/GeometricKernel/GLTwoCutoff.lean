import Langlands.TraceFormula.GeometricKernel.GLTwo
import Langlands.Global.ArthurTruncation

/-! # Local finiteness of the strict Borel cutoff for `GL₂` -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- The root height is invariant under the rational Borel and positive centre.
The translated exponentials have a common summable majorant on each compact set.
In particular only finitely many cosets can have an active cutoff there. -/
def CutoffStatement : Prop :=
  let Z := RestrictionSplitCentre.canonicalSubgroup ℚ group
  let X := LeftCosetSpace (borel.subgroupOf principal)
  borel ≤ principal ∧
  (∀ g : principal, g.val ∈ borel ↔
    RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2 g ∈
      Langlands.GeneralLinear.upperTriangularSubgroup 2 ℚ) ∧
  Continuous rootHeight ∧
  (∀ b ∈ borel, ∀ x, rootHeight (b * x) = rootHeight x) ∧
  (∀ z ∈ Z, ∀ x, rootHeight (z * x) = rootHeight x) ∧
  (∀ t : ℝ, ArthurTruncation.IsLocallyBoundedInvariant borel (cutoff t)) ∧
  ∀ C : Set Points, IsCompact C →
    (∃ W : X → ℝ, Summable W ∧ ∀ c : X, ∀ x ∈ C,
      Real.exp (2 * rootHeight ((c.out : principal).val * x)) ≤ W c) ∧
    ∀ t : ℝ, {c : X | ∃ x ∈ C, cutoff t ((c.out : principal).val * x) ≠ 0}.Finite

end Langlands.TraceFormula.GeometricKernel.GLTwo
