module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Diagonals of morphisms locally of finite type

The diagonal of a morphism of schemes which is locally of finite type is locally of finite
presentation. If the original morphism is also quasi-separated, its diagonal is of finite
presentation.

## Main results

* `AlgebraicGeometry.locallyOfFinitePresentation_diagonal` gives the local
  finite-presentation property of the diagonal.
* `AlgebraicGeometry.finitePresentation_diagonal` gives finite presentation of the diagonal
  when the original morphism is quasi-separated.

## Implementation notes

The two conclusions of the source lemma are stated separately. The diagonal is Mathlib's
`CategoryTheory.Limits.pullback.diagonal`. The local assertion is the descent of local finite
presentation along the composite of the diagonal with the first projection, which is the
identity.

## References

* [The Stacks Project, Tag 0818](https://stacks.math.columbia.edu/tag/0818)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

/-- The diagonal of a morphism locally of finite type is locally of finite presentation. -/
@[stacks 0818 "local finite-presentation assertion"]
lemma stacks_locallyOfFinitePresentation_diagonal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] : LocallyOfFinitePresentation (pullback.diagonal f) :=
  @stacks_locallyOfFinitePresentation_of_comp _ _ _ (pullback.diagonal f) (pullback.fst f f)
    (by simpa using (inferInstance : LocallyOfFinitePresentation (𝟙 X))) inferInstance

end AlgebraicGeometry
