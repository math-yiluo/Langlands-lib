import Langlands.TraceFormula.TwistedDiscrete.TwistedCoroots
import Mathlib.LinearAlgebra.Determinant

/-! # A simultaneous choice of walls for projected coroot bases -/

noncomputable section
set_option autoImplicit false

open Module

namespace Langlands.TraceFormula.TwistedDiscrete

open TwistedCoroots

namespace ProjectedWalls

variable {H A ι Par : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup A] [Module ℝ A]
    (S : Submodule ℝ A) (t : Module.End ℝ A) (π : H →ₗ[ℝ] A) (v : ι → H)

/-- Ordered tuples retain the labels of the original positive normals. -/
abbrev Tuples := ↥(orderedBases S t (π ∘ v))

/-- The reference basis specifies the volume normalization on the quotient. -/
def covolume (b : Basis (Fin (degree S t)) ℝ (A ⧸ relations S t))
    (β : Tuples S t π v) : ℝ := |b.det β.property.choose|

/-- Intersect the affine walls with intercepts given by the indicated slots of `μ`. -/
def vertex (β : Tuples S t π v) (σ : Fin (degree S t) → Fin (degree S t))
    (μ : Fin (degree S t) → Dual ℝ H) : Dual ℝ (A ⧸ relations S t) :=
  (coordinates β.property).symm (fun i => μ (σ i) (v (β.val i)))

/-- Displacement of this vertex from wall `a` in copy `j`, in ordinary coordinates. -/
def slack (β : Tuples S t π v) (σ : Fin (degree S t) → Fin (degree S t))
    (j : Fin (degree S t)) (a : ι) (μ : Fin (degree S t) → Dual ℝ H) : ℝ :=
  vertex S t π v β σ μ ((relations S t).mkQ (π (v a))) - μ j (v a)

/-- Avoid every non-identically-zero extra incidence, including those with repeated slots. -/
def GeneralPosition (μ : Fin (degree S t) → Dual ℝ H) : Prop :=
  ∀ β σ j a, (∃ ν, slack S t π v β σ j a ν ≠ 0) → slack S t π v β σ j a μ ≠ 0

/-- Parabolics indexed by the full set of realizable regular sign patterns.
`v` takes one positive normal per ordinary wall hyperplane. -/
structure Chambers (pos : Par → ι → Prop) (P : Par) : Prop where
  nonzero : ∀ a, v a ≠ 0
  reduced : ∀ a b, a ≠ b → v a ∉ Submodule.span ℝ ({v b} : Set H)
  base : ∀ a, pos P a
  unique : Function.Injective pos
  realize : ∀ Q, ∃ x : Dual ℝ H, (∀ a, x (v a) ≠ 0) ∧ ∀ a, pos Q a ↔ 0 < x (v a)
  complete : ∀ x : Dual ℝ H, (∀ a, x (v a) ≠ 0) → ∃ Q, ∀ a, pos Q a ↔ 0 < x (v a)

/-- The first chamber is positive along the separating coroot. -/
def Adjacent (pos : Par → ι → Prop) (a : ι) (Q R : Par) : Prop :=
  pos Q a ∧ ¬ pos R a ∧ ∀ c, c ≠ a → (pos Q c ↔ pos R c)

/-- Simultaneous oriented wall choices, one tuple of pairs per basis. -/
abbrev Choices (Par : Type*) := Tuples S t π v → Fin (degree S t) → Par × Par

/-- The common intersection for a basis lies in the relative interior of each selected wall
when translated by the negative of the corresponding displacement. -/
def Selects (pos : Par → ι → Prop) (μ : Fin (degree S t) → Dual ℝ H)
    (X : Choices S t π v Par) : Prop :=
  ∀ β i, Adjacent pos (β.val i) (X β i).1 (X β i).2 ∧
    slack S t π v β id i (β.val i) μ = 0 ∧
    ∀ a, a ≠ β.val i → slack S t π v β id i a μ ≠ 0 ∧
      (pos (X β i).1 a ↔ 0 < slack S t π v β id i a μ)

end ProjectedWalls

open ProjectedWalls

/-- Existence of a generic displacement and uniqueness of its entire wall selector. -/
def ProjectedWallSelectorStatement : Prop :=
  ∀ {H A ι Par : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A] [Finite ι]
    (S : Submodule ℝ A) (t : Module.End ℝ A) (π : H →ₗ[ℝ] A) (v : ι → H)
    (pos : Par → ι → Prop) (P : Par), Chambers v pos P →
    (∃ μ, GeneralPosition S t π v μ) ∧
    (∀ μ, GeneralPosition S t π v μ → ∃! X, Selects S t π v pos μ X)

end Langlands.TraceFormula.TwistedDiscrete
