import Langlands.TraceFormula.GeometricKernel.GLTwo
import Langlands.Endoscopy.Truncation.PinnedBlocksProof
import Langlands.Global.AdelicWeilPointTransport
import Langlands.Global.AdelicGLBlockSiegel

/-! # Split `GL₂` with the signed inverse transpose -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme AdelicGroupPoints

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- The split pinned involution in the signed antidiagonal basis. -/
def pinned : group ≅ group := Endoscopy.Truncation.pinnedIso (CommRingCat.of ℚ) 2

/-- Diagonal with archimedean logarithms `(u/2, -u/2)` and trivial finite part. -/
def ray (u : ℝ) : Points :=
  (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2).symm
    (PrimitiveAdelicHeight.positiveDiagonal ℚ 2
      (Multiplicative.ofAdd (fun j => if j = 0 then u / 2 else -(u / 2))))

/-- A point with bounded outer factors and prescribed diagonal parameter.
The left factor must be upper triangular. -/
def InSiegel (C : Set Points) (u : ℝ) (x : Points) : Prop :=
  ∃ b ∈ C, ∃ k ∈ C, (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2 b).val 1 0 = 0 ∧
    x = b * ray u * k

variable (θ : group ≅ group) (ω : Points →* Circle) (f : Points → ℂ)

/-- The full twisted rational kernel in left coordinates. -/
def twistedGroupKernel (x y : Points) : ℂ :=
  ∑' d : principal, (ω y : ℂ) * average f (x⁻¹ * d.val * adelicPointsIso ℚ θ y)

/-- The twisted Borel kernel with the mass-one radical quotient measure. -/
def twistedBorelKernel : Points → Points → ℂ :=
  let N := AdelicSubgroupPoints.adelicPoints ℚ group radical
  let Λ := AdelicSubgroupPoints.rationalSubgroup ℚ group radical
  haveI : IsClosed (N : Set Points) := GeneralLinearBlockUnipotent.isClosed_adelicPoints ℚ
    (rfl : 1 + 1 = 2)
  parabolicKernel borel N Λ
    (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure ℚ group radical)
    (adelicPointsIso ℚ θ).toMulEquiv ω (average f) Set.univ

/-- Signed sum for the identity or the pinned automorphism. -/
def twistedDiagonal (t : ℝ) (x : Points) : ℂ :=
  twistedGroupKernel θ ω f x x -
    parabolicDiagonal principal borel (cutoff t) (twistedBorelKernel θ ω f) x

/-- Evaluation on the canonical quotient with a chosen representative. -/
def twistedQuotientDiagonal (t : ℝ) (q : RestrictionSplitCentre.CanonicalQuotient ℚ group) : ℂ :=
  twistedDiagonal θ ω f t (q.out : Points)

end Langlands.TraceFormula.GeometricKernel.GLTwo
