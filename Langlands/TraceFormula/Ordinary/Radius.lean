import Langlands.Algebra.HarishChandra.InvariantEvaluation
import Langlands.Algebra.HarishChandra.SplitCartanWeyl
import Langlands.Representation.RealReductive.HarishChandraParameterExistenceProof
import Langlands.Representation.RealReductive.HarishChandraParameterOrbits
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelection

/-! # Imaginary radius of an archimedean infinitesimal character -/

noncomputable section

open Langlands.RealReductive Langlands.Algebra Langlands.Algebra.HarishChandra
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped Manifold ContDiff TensorProduct CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

section Lie

variable (L : Type*) [LieRing L] [LieAlgebra ℂ L]

/-- A split Cartan and coordinates of a real orthonormal frame in it.
The dual Euclidean form on imaginary components is Weyl invariant. -/
structure CartanFrame where
  H : LieSubalgebra ℂ L
  split : IsSplitCartan H
  n : ℕ
  basis : Module.Basis (Fin n) ℂ H
  real_roots : ∀ α : H → ℂ, LieModule.weightSpace L α ≠ ⊥ → ∀ i, (α (basis i)).im = 0
  weyl : ∀ (s : absoluteWeylGroup H) (Λ : H →ₗ[ℂ] ℂ),
    ∑ i, ((s.val Λ) (basis i)).im ^ 2 = ∑ i, (Λ (basis i)).im ^ 2

namespace CartanFrame

variable {L} (C : CartanFrame L)

/-- Norm of the imaginary part in the chosen coordinates. -/
def parameterRadius (Λ : C.H →ₗ[ℂ] ℂ) : ℝ :=
  Real.sqrt (∑ i, (Λ (C.basis i)).im ^ 2)

theorem parameterRadius_weyl (s : absoluteWeylGroup C.H) (Λ : C.H →ₗ[ℂ] ℂ) :
    C.parameterRadius (s.val Λ) = C.parameterRadius Λ := by
  simp only [parameterRadius, C.weyl]

theorem parameterRadius_eq_zero_iff (Λ : C.H →ₗ[ℂ] ℂ) :
    C.parameterRadius Λ = 0 ↔ ∀ i, (Λ (C.basis i)).im = 0 := by
  unfold parameterRadius
  rw [Real.sqrt_eq_zero (by positivity), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

variable [FiniteDimensional ℂ L]
local notation "Char" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ

/-- A representative in the Harish-Chandra parameter orbit. -/
def parameter (ν : Char) : C.H →ₗ[ℂ] ℂ :=
  (harishChandraParameterExistence L C.H C.split ν).choose

theorem isParameter (ν : Char) : IsHarishChandraParameter C.H (C.parameter ν) ν :=
  (harishChandraParameterExistence L C.H C.split ν).choose_spec

/-- The infinitesimal radius is a function of the enveloping-centre character. -/
def radius (ν : Char) : ℝ := C.parameterRadius (C.parameter ν)

theorem radius_nonneg (ν : Char) : 0 ≤ C.radius ν := Real.sqrt_nonneg _

theorem radius_eq {ν : Char} {Λ : C.H →ₗ[ℂ] ℂ} (hΛ : IsHarishChandraParameter C.H Λ ν) :
    C.radius ν = C.parameterRadius Λ := by
  have : Finite (absoluteWeylGroup C.H) := C.split.finite_rootReflectionGroup
  obtain ⟨s, hs⟩ := ((harishChandraParameter_orbits harishChandraIsomorphism
    invariantEvaluation C.split).2 Λ (C.parameter ν)).mp ⟨ν, hΛ, C.isParameter ν⟩
  unfold radius
  rw [← hs, C.parameterRadius_weyl]

end CartanFrame

end Lie

section Adelic

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- A frame on the complexified Lie algebra of `TwistedDiscrete.CanonicalInfinitesimalCharacter`. -/
abbrev ArchCartanFrame : Type :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  CartanFrame (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
    (InfiniteAdelicGroupPoints F G))

/-- Radius for the labels of the ordinary specialization of the normalized discrete trace. -/
def infinitesimalRadius (C : ArchCartanFrame F G hsmooth)
    (ν : TwistedDiscrete.CanonicalInfinitesimalCharacter F G hsmooth) : ℝ :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  CartanFrame.radius C ν

theorem infinitesimalRadius_nonneg (C : ArchCartanFrame F G hsmooth)
    (ν : TwistedDiscrete.CanonicalInfinitesimalCharacter F G hsmooth) :
    0 ≤ infinitesimalRadius F G hsmooth C ν := Real.sqrt_nonneg _

end Adelic

end Langlands.TraceFormula.Ordinary
