module

public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Morphisms of topoi

A *morphism of topoi* `f : E → F` between Grothendieck topoi is a pair of adjoint functors
`f⁻¹ ⊣ f_*` with `f_* : E ⥤ F` and `f⁻¹ : F ⥤ E` such that `f⁻¹` is left exact. It is stated
for arbitrary categories, so that it applies both to sheaf categories `Sheaf J A` and to the
category of sets in the guise of `Type w` (which is `Sh(pt)`).

## Main definitions

* `MorphismOfTopoi`: a morphism of topoi, i.e. an adjoint pair whose left adjoint is left exact.
* `MorphismOfTopoi.id`: the identity morphism of topoi.
* `MorphismOfTopoi.comp`: composition of morphisms of topoi.

## Main results

* `Adjunction.comp_homEquiv_apply`: transposing along a composite adjunction is transposing
  twice.
* `CategoryTheory.Functor.IsMorphismOfSites.morphismOfTopoi`: a morphism of sites `f : D → C`,
  given by a continuous functor `u : C ⥤ D` whose sheaf pullback `u_s` is exact, induces a
  morphism of topoi `Sh(D) → Sh(C)` with `f⁻¹ = u_s` and `f_* = u^s`.
-/

@[expose] public section

open CategoryTheory Limits

/-- A *morphism of topoi* `f : E → F` is the data of a *pushforward* `f_* : E ⥤ F`, an *inverse
image* `f⁻¹ : F ⥤ E`, an adjunction `f⁻¹ ⊣ f_*`, and the requirement that `f⁻¹` be left exact, i.e.
commute with finite limits.

Note the direction: `E` is the source topos and `F` the target, so that a morphism
`f : Sh(D) → Sh(C)` is a `MorphismOfTopoi (Sheaf K A) (Sheaf J A)`. -/
structure MorphismOfTopoi.{v, u, v', u'} (E : Type u) [Category.{v} E]
    (F : Type u') [Category.{v'} F] where
  /-- The direct image (pushforward) `f_* : E ⥤ F`. -/
  pushforward : E ⥤ F
  /-- The inverse image `f⁻¹ : F ⥤ E`. -/
  inverseImage : F ⥤ E
  /-- The inverse image is left adjoint to the pushforward. -/
  adj : inverseImage ⊣ pushforward
  /-- The inverse image is left exact: it commutes with finite limits. -/
  preservesFiniteLimits : PreservesFiniteLimits inverseImage

namespace MorphismOfTopoi

universe v u v' u' v'' u''

variable {E : Type u} [Category.{v} E] {F : Type u'} [Category.{v'} F]
  {G : Type u''} [Category.{v''} G]

end MorphismOfTopoi

universe w
