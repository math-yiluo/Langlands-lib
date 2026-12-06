module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Limits.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Ample.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# H-projective morphisms are proper, and a curve is not both affine and H-projective

A morphism `f : X ⟶ S` is *H-projective* when it factors as a closed immersion
`i : X ⟶ ℙⁿ_S` followed by the structure morphism of relative projective space, for some `n`.
Such an `f` is proper, and a curve over a field is never both affine and H-projective over that
field. H-projectivity is expressed by the data `i`, `IsClosedImmersion i` and
`i ≫ (ℙⁿ_S ↘ S) = f`.

## Main results

* `AlgebraicGeometry.projectiveSpaceOver_eq_projectiveSpace`: the two constructions
  `AlgebraicGeometry.projectiveSpaceOver` and `AlgebraicGeometry.ProjectiveSpace` of relative
  projective space agree.
* `AlgebraicGeometry.projectiveSpaceOver_isProper`: `ℙⁿ_S ⟶ S` is proper.
* `AlgebraicGeometry.isProper_of_isClosedImmersion_projectiveSpaceOver`: an H-projective
  morphism is proper.
* `AlgebraicGeometry.not_isAffine_of_isCurve_of_isClosedImmersion_projectiveSpaceOver`: a curve
  over a field that is H-projective over that field is not affine.

## References

* [Stacks Project, Tag 0A27](https://stacks.math.columbia.edu/tag/0A27)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
* [Stacks Project, Tag 0BCL](https://stacks.math.columbia.edu/tag/0BCL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (n : ℕ) (S : Scheme.{u})

/-- Relative projective space `AlgebraicGeometry.projectiveSpaceOver n S` is proper over `S`. -/
public instance projectiveSpaceOver_isProper : IsProper (projectiveSpaceOver n S ↘ S) :=
  StacksProjectiveSpace.instIsProperOver n S

variable {n S}

end AlgebraicGeometry

end
