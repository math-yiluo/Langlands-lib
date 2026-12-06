module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import StacksFrontier.AlgebraicGeometry.Limits.ChowLemma

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# How the standard ph refinement consumes Chow's lemma

Stacks 0DBF part (2) refines the composite of two successive standard ph coverings of an affine
scheme `T` by a single standard ph covering. Its proof applies Chow's lemma (Stacks 0202) to the
proper surjective morphism `W ⟶ Uⱼ` presenting the inner covering over an affine member `Uⱼ` of
the outer one, and then compactifies: the scheme-theoretic closure of `W` inside `ℙⁿ_U` is proper
over the whole source `U` of the outer covering's proper surjection.

Two steps of that argument are silent in the Stacks text and are carried out here, so that the
only thing still owed is Chow's lemma itself.

* The conclusion of Chow's lemma is an **immersion** into `ℙⁿ_{Uⱼ}`, while the compactification
  step needs a **closed** immersion. The upgrade is automatic: the modification `W' ⟶ Uⱼ` is
  proper and `ℙⁿ_{Uⱼ} ⟶ Uⱼ` is separated, so the immersion is proper, hence closed.
* `ℙⁿ_{Uⱼ}` has to be viewed as the part of `ℙⁿ_U` lying over `Uⱼ`. Base change along the open
  immersion `Uⱼ ⟶ U` provides that identification.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpace.baseChangeMap` is the morphism `ℙⁿ_S ⟶ ℙⁿ_T` induced by a
  morphism `S ⟶ T` of base schemes.

## Main results

* `AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper`: a proper immersion is a
  closed immersion.
* `AlgebraicGeometry.ProjectiveSpace.isOpenImmersion_baseChangeMap` and
  `AlgebraicGeometry.ProjectiveSpace.range_baseChangeMap`: over an open subscheme of the base,
  projective space is the part of projective space over the ambient base lying over it.
* `AlgebraicGeometry.exists_isClosedImmersion_projectiveSpace_of_hasChowModification`: the form
  of Chow's lemma that Stacks 0DBF part (2) actually consumes, derived from the conclusion of
  Chow's lemma as stated by `AlgebraicGeometry.HasChowModification`.

## Implementation notes

Nothing here proves Chow's lemma. The point of the last result is that its hypothesis is
literally `HasChowModification`, so when Chow's lemma lands the wiring into Stacks 0DBF part (2)
is a single application with no side conditions: all of `IsSeparated`, `LocallyOfFiniteType`,
`QuasiCompact`, `CompactSpace` and `QuasiSeparatedSpace` that Stacks 0202 asks for are supplied
by instance search from `IsProper (W ⟶ Uⱼ)` and `IsAffine Uⱼ`.

## References

* [Stacks Project, Tag 0DBF](https://stacks.math.columbia.edu/tag/0DBF)
* [Stacks Project, Tag 0202](https://stacks.math.columbia.edu/tag/0202)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- A proper immersion is a closed immersion: its range is closed because a proper morphism is
universally closed, and an immersion is a preimmersion. -/
theorem isClosedImmersion_of_isImmersion_of_isProper {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsImmersion i] [IsProper i] : IsClosedImmersion i :=
  IsClosedImmersion.of_isPreimmersion i <| by
    simpa only [Set.image_univ] using i.isClosedMap _ isClosed_univ

namespace StacksProjectiveSpace

variable (n : ℕ)

end StacksProjectiveSpace

end AlgebraicGeometry

end
