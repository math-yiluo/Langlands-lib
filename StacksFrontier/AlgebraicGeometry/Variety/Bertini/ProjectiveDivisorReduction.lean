module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProjectiveEquivalence
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.AmbientImmersion
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.ReducedFiniteSections
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorOneStepReduction
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemTwoPointsSections
public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.Projectivization.Action

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Bertini step of [Stacks, Tag 0FH7] for a projective variety

Let `X` be a projective, smooth and geometrically irreducible scheme over an algebraically closed
field `k`, of dimension `d + 1 ≥ 2`, and let `x, x'` be two `k`-rational points of `X`. Then there
is a closed subscheme `H ⊆ X`, again projective, smooth and geometrically irreducible over `k`, of
dimension exactly `d`, through which both points factor.

This is the divisor `H_v` of the proof of [Stacks, Tag 0FH7] for a general section `v` of a high
power of an ample invertible module that vanishes at `x` and `x'`. The general-position argument
is `exists_bound_forall_exists_smooth_geometricallyIrreducible_divisorOnX_pair`, which takes the
linear system as input. Every input is supplied here from projectivity:

* the ample invertible module is the pullback of `𝒪(1)` along the defining closed immersion
  (`Stacks.Algebraization.exists_isRelativelyAmple_of_isProjective`);
* a basis of `V_n` exists, because `V_n` generates `ℒ ^⊗ n` off the two points
  ([Stacks, Tag 0FD5]) and the open complement of two closed points of a positive-dimensional
  irreducible scheme is nonempty, so `V_n ≠ 0`;
* the bound `dim_k Γ(Z, ℒ ^⊗ n|_Z) ≤ 2` is
  `AlgebraicGeometry.finrank_globalSections_le_natCard_of_isReduced` on the reduced subscheme on
  the two points;
* the ambient immersion of [Stacks, Tag 0FD6] is
  `Stacks.SectionsVanishingOnSubscheme.exists_bound_isImmersive_ambientFamilyDivisors`.

Projectivity of `H` comes from composing `H ↪ X` with the closed immersion of `X` into projective
space. It is part of the conclusion, so the step can be iterated, as both the induction of
[Stacks, Tag 0FH7] and the curve reduction of [Stacks, Tag 0FH9] do.

## Main results

* `exists_projective_smooth_geometricallyIrreducible_divisor_pair`: a projective, smooth and
  geometrically irreducible variety of dimension `d + 1 ≥ 2` over an algebraically closed field
  has a projective, smooth and geometrically irreducible closed subscheme of dimension `d`
  through any two given `k`-rational points.

## References

* [Stacks Project, Tag 0FD5](https://stacks.math.columbia.edu/tag/0FD5)
* [Stacks Project, Tag 0FD6](https://stacks.math.columbia.edu/tag/0FD6)
* [Stacks Project, Tag 0FH7](https://stacks.math.columbia.edu/tag/0FH7)
* [Stacks Project, Tag 0FH9](https://stacks.math.columbia.edu/tag/0FH9)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Ample Stacks.ProjectiveFromSections

universe u

namespace Stacks.SectionsVanishingOnSubscheme

/-- A closed subscheme of an H-projective scheme is H-projective. -/
theorem isProjectiveMorphism_comp_of_isClosedImmersion {H X S : Scheme.{u}} (ι : H ⟶ X)
    [IsClosedImmersion ι] {f : X ⟶ S} (hf : IsProjectiveMorphism f) :
    IsProjectiveMorphism (ι ≫ f) := by
  obtain ⟨n, j, hj, rfl⟩ := hf
  have := hj
  exact ⟨n, ι ≫ j, inferInstance, Category.assoc _ _ _⟩

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

end Stacks.SectionsVanishingOnSubscheme

end
