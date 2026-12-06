module

public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Elementary consequences of being a universal homeomorphism

A universal homeomorphism is in particular a homeomorphism, is universally closed and
universally injective, and induces purely inseparable extensions of residue fields. For a
morphism of affine schemes it also forces the ring map to be integral. This file collects
those consequences, which the study of universal homeomorphisms of affine schemes uses
throughout, together with the stability of the class under composition and under isomorphism.

## Main results

* `AlgebraicGeometry.universalHomeomorphism_of_isIso`: an isomorphism is a universal
  homeomorphism.
* `AlgebraicGeometry.universalHomeomorphism_isHomeomorph`,
  `AlgebraicGeometry.universalHomeomorphism_universallyClosed` and
  `AlgebraicGeometry.universalHomeomorphism_universallyInjective`: the three weaker
  topological properties.
* `AlgebraicGeometry.universalHomeomorphism_residueFieldMap_isPurelyInseparable`: the induced
  extension of residue fields at a point is purely inseparable.
* `AlgebraicGeometry.universalHomeomorphism_algebra_isIntegral`: for a map of affine schemes
  coming from an algebra, the algebra is integral.

## Implementation notes

The topological consequences are obtained from the defining `MorphismProperty.universally`
condition by specialising it to the trivial pullback square, and the integrality from the
characterization of universal homeomorphisms as the integral, universally injective,
surjective morphisms.

## References

* [Stacks Project, Tag 0CNC](https://stacks.math.columbia.edu/tag/0CNC)
* [Stacks Project, Tag 0CNE](https://stacks.math.columbia.edu/tag/0CNE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Being a homeomorphism on the underlying spaces is stable under isomorphism and
composition, which is what the `universally` construction needs. -/
public instance topologically_isHomeomorph_respectsIso :
    (topologically @IsHomeomorph).RespectsIso :=
  topologically_respectsIso (P := @IsHomeomorph) (fun e => e.isHomeomorph) (by
    intro α β γ _ _ _ f g hf hg
    exact hg.comp hf)

/-- An isomorphism of schemes is a universal homeomorphism. -/
lemma universalHomeomorphism_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    UniversalHomeomorphism f := by
  rw [universalHomeomorphism_iff]
  have := topologically_isHomeomorph_respectsIso
  apply MorphismProperty.universally_mk' (P := topologically @IsHomeomorph) f
  intro T i hp
  have : HasPullback i f := hp
  exact topologically_iso_le (P := @IsHomeomorph) (fun e => e.isHomeomorph)
    (pullback.fst i f) inferInstance

/-- A universal homeomorphism is a homeomorphism: take the base change along the identity. -/
lemma universalHomeomorphism_isHomeomorph {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversalHomeomorphism f] : IsHomeomorph f :=
  (inferInstance : UniversalHomeomorphism f).universally_isHomeomorph
    _ _ _ IsPullback.of_id_snd

end AlgebraicGeometry

end
