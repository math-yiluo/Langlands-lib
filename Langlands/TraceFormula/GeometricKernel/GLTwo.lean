import Langlands.TraceFormula.GeometricKernel.Basic
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicGLRationalIwasawaBounds
import Langlands.Global.GeneralLinearBlockIntrinsicMeasure
import Langlands.Global.GeneralLinearStandardParabolicFamily

/-! # The Borel subtraction for the ordinary kernel of `GL₂` over `ℚ` -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

/-- Split `GL₂` over `ℚ`. -/
abbrev group := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of ℚ)

local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- The ambient adelic group. -/
abbrev Points := AdelicGroupPoints ℚ group

/-- The principal image in the adelic group. -/
abbrev principal : Subgroup Points := AdelicGroupPoints.rationalSubgroup ℚ group

/-- The rational Borel in the standard family, with block sizes `1,1`. -/
def borel : Subgroup Points :=
  let p := (GeneralLinearStandardFamily.family ℚ 2).p
    (GeneralLinearStandardFamily.blockIndex ℚ 2 (Langlands.GeneralLinear.BlockShape.singletons 2))
  (AdelicGroupPoints.rationalSubgroup ℚ _).map (AdelicGroupPoints.map ℚ _ group p).toMonoidHom

/-- The actual upper unitriangular subgroup functor. -/
abbrev radical := GeneralLinearBlockUnipotent.subgroup ℚ (rfl : 1 + 1 = 2)

/-- Central averaging of the original test. -/
def average (f : Points → ℂ) : Points → ℂ :=
  centralAverage (RestrictionSplitCentre.canonicalSubgroup ℚ group)
    (RestrictionSplitCentre.positiveCentreHaarMeasure ℚ group
      (isConnectedReductive_generalLinear ℚ (Fin 2))) f

/-- The full rational kernel for the identity twist. -/
def groupKernel (f : Points → ℂ) (x y : Points) : ℂ :=
  ∑' d : principal, average f (x⁻¹ * d.val * y)

/-- The integral over the upper unitriangular rational quotient. -/
def borelKernel (f : Points → ℂ) : Points → Points → ℂ :=
  let N := AdelicSubgroupPoints.adelicPoints ℚ group radical
  let Λ := AdelicSubgroupPoints.rationalSubgroup ℚ group radical
  haveI : IsClosed (N : Set Points) := GeneralLinearBlockUnipotent.isClosed_adelicPoints ℚ
    (rfl : 1 + 1 = 2)
  ordinaryKernel borel N Λ
    (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure ℚ group radical) (average f)

/-- Simple-root coordinate of the standard Iwasawa height. -/
def rootHeight (x : Points) : ℝ :=
  let h := PrimitiveAdelicHeight.iwasawaLog ℚ 2 (GeneralLinearGroupPoints.adelicHomeomorph ℚ 2 x)
  h 0 - h 1

/-- Strict cutoff for the parameter `t = α(T)`. -/
def cutoff (t : ℝ) (x : Points) : ℂ := if t < rootHeight x then 1 else 0

/-- The full diagonal minus the translated Borel contribution. -/
def diagonal (t : ℝ) (f : Points → ℂ) (x : Points) : ℂ :=
  groupKernel f x x - parabolicDiagonal principal borel (cutoff t) (borelKernel f) x

/-- Evaluation on a chosen representative of the split-centre quotient. -/
def quotientDiagonal (t : ℝ) (f : Points → ℂ)
    (q : RestrictionSplitCentre.CanonicalQuotient ℚ group) : ℂ :=
  diagonal t f (q.out : Points)

end Langlands.TraceFormula.GeometricKernel.GLTwo
