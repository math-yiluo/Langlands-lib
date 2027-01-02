import Langlands.TraceFormula.TwistedDiscrete.InducedLevelBlocks
import Langlands.TraceFormula.TwistedDiscrete.NormOneFrame
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Compatible Casimir actions on normalized induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {d n : ℕ}

/-- Sum of second derivatives in the indicated directions, evaluated at the identity. -/
def squareSumAtOne (hs : SmoothOfRelativeDimension d G.X.hom) (Y : Fin n → smoothModel F d)
    (I : Finset (Fin n)) (c : InfiniteAdelicGroupPoints F G → ℂ) : ℂ :=
  ∑ i ∈ I, orbitD hs (Y i) (orbitD hs (Y i) c) 1

/-- The compact directions account for the full compact tangent space. Their
sum of squares is invariant even under the other components of the compact. -/
def CasimirBasis (hs : SmoothOfRelativeDimension d G.X.hom)
    (K : Subgroup (InfiniteAdelicGroupPoints F G))
    (Y : Fin n → smoothModel F d) (I : Finset (Fin n)) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  AdaptedFrame hs K Y I ∧ LinearIndependent ℝ Y ∧
  (∀ c : ℝ → InfiniteAdelicGroupPoints F G, ContMDiff 𝓘(ℝ) 𝓘(ℝ, smoothModel F d) ∞ c →
    c 0 = 1 → (∀ t, c t ∈ K) →
    mfderiv 𝓘(ℝ) 𝓘(ℝ, smoothModel F d) c 0 (1 : ℝ) ∈ Submodule.span ℝ (Y '' ↑I)) ∧
  ∀ k ∈ K, ∀ f : InfiniteAdelicGroupPoints F G → ℂ, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ f →
    squareSumAtOne hs Y I (fun g => f (k * g * k⁻¹)) = squareSumAtOne hs Y I f

/-- Casimir eigenvalue on a whole isotypic subspace, tested against arbitrary vectors.
The smooth rows must span densely. -/
def IsCasimirScalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hs : SmoothOfRelativeDimension d G.X.hom) (Y : Fin n → smoothModel F d) (I : Finset (Fin n))
    (ρ : Representation ℂ (AdelicGroupPoints F G) E) (W : Submodule ℂ E) (a : ℝ) : Prop :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hs
  let S := {y : E | y ∈ W ∧ ∀ v, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ (twistedOrbit ρ 1 y v)}
  W ≤ (Submodule.span ℂ S).topologicalClosure ∧
  ∀ y ∈ S, ∀ v, let c := twistedOrbit ρ 1 y v
    squareSumAtOne hs Y Finset.univ c - 2 * squareSumAtOne hs Y I c = (a : ℂ) * inner ℂ y v

/-- The polynomial height used in the adjacent bounds and in the counting estimate. -/
def casimirHeight {J : Type*} (πValue τValue : J → ℝ) (j : J) : ℝ :=
  1 + πValue j ^ 2 + τValue j ^ 2

variable [IsAffineHom G.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G}

namespace InducingParabolic

/-- The two real tangent frames, the square of the parameter norm and the parabolic shift. -/
structure CasimirFrame (X : InducingParabolic D M) where
  n : ℕ
  Y : Fin n → smoothModel F D.d
  I : Finset (Fin n)
  dM : ℕ
  hsM : SmoothOfRelativeDimension dM M.X.hom
  KM : Subgroup (InfiniteAdelicGroupPoints F M)
  nM : ℕ
  Z : Fin nM → smoothModel F dM
  IM : Finset (Fin nM)
  q : QuadraticForm ℝ (RealCharacterParameter F X.P)
  shift : ℝ

variable {X : InducingParabolic D M}

/-- Both signed second-order elements are central. The parameter form is positive definite. -/
def CasimirFrame.Adapted (C : X.CasimirFrame) : Prop :=
  CasimirBasis D.hsmooth D.archCompact C.Y C.I ∧
  Langlands.CompactIwasawa.IsMaximalCompact C.KM ∧ CasimirBasis C.hsM C.KM C.Z C.IM ∧
  (∀ ν, ν ≠ 0 → 0 < C.q ν) ∧ C.shift ≤ 0

/-- Scalar of `1 - Ω + 2 Ω_K` at an imaginary parameter. -/
def CasimirFrame.mu (C : X.CasimirFrame) {J : Type*} (πValue τValue : J → ℝ)
    (j : J) (ν : RealCharacterParameter F X.P) : ℝ :=
  1 + C.q ν - πValue j + 2 * τValue j - C.shift

/-- The Levi and compact scalars are identified by differential equations.
The induced equation uses the full frame, and also its projection whenever the
action factors through the norm-one projection. -/
def HasBlockCasimir (X : InducingParabolic D M)
    (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space)
    (K : OpenSubgroup (FiniteAdelicGroupPoints F G)) (C : X.CasimirFrame)
    (πValue τValue : X.OccurringType (ρ 0) K → ℝ) : Prop :=
  C.Adapted ∧
  (∀ i j, i.val.π = j.val.π → πValue i = πValue j) ∧
  (∀ i j, i.val.τ = j.val.τ → τValue i = τValue j) ∧
  (∀ j, IsCasimirScalar C.hsM C.Z C.IM
    (canonicalL2RightAction F M centralSplitTorusCharacter X.r.isCompatible.levi.isConnectedReductive)
    j.val.π (πValue j)) ∧
  (∀ j, 0 ≤ τValue j ∧ πValue j + C.shift ≤ τValue j) ∧
  (∀ g, ρ 0 (normOneEnd D.hG g) = ρ 0 g) ∧
  ∀ j, ∀ y ∈ X.levelBlock (ρ 0) K j, ∀ ν,
    (∀ v, -squareSumAtOne D.hsmooth C.Y C.I (twistedOrbit (ρ ν) 1 y v) =
      (τValue j : ℂ) * inner ℂ y v) ∧
    SmoothEigenrow D.hsmooth C.Y (ρ ν) y (C.mu πValue τValue j ν : ℂ) ∧
    ((∀ g, ρ ν (normOneEnd D.hG g) = ρ ν g) →
      SmoothEigenrow D.hsmooth (normOneTangent D.hsmooth D.hG ∘ C.Y) (ρ ν) y
        (C.mu πValue τValue j ν : ℂ))

end InducingParabolic

/-- One compatible choice of Casimirs for every level, with a uniform version of (11.1). -/
def InducedCasimirStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M)
    (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space),
    IsImaginaryInducedAction X ρ →
    ∃ (C : X.CasimirFrame) (b : ℝ), C.Adapted ∧ 0 < b ∧
    ∀ (K : OpenSubgroup (FiniteAdelicGroupPoints F G)), IsCompact (K : Set (FiniteAdelicGroupPoints F G)) →
    finiteLevel K ≤ D.K →
    ∃ πValue τValue : X.OccurringType (ρ 0) K → ℝ,
      X.HasBlockCasimir ρ K C πValue τValue ∧
      ∀ j ν, 1 ≤ C.mu πValue τValue j ν ∧
        casimirHeight πValue τValue j + C.q ν ≤ b * C.mu πValue τValue j ν ^ 2


end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
