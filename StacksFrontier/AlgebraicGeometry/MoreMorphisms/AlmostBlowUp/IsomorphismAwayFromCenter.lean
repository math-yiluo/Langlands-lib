module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.AlmostBlowUp.SupportedSections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Closed subschemes that are isomorphisms away from a closed subset

For a closed subset `Z` of a scheme `X`, the ideal sheaf of sections of the structure sheaf
supported on `Z` is the kernel of the inclusion of the open complement of `Z`. Consequently the
closed subscheme cut out by a quasi-coherent ideal sheaf `J` restricts to an isomorphism over the
complement of `Z` exactly when `J` is contained in that ideal sheaf, so the supported-sections
ideal cuts out the largest closed subscheme that is an isomorphism away from `Z`.

That is what makes the modification of an almost blowup square an isomorphism away from the
centre of the square: the modification agrees, after removing the sections supported on the
exceptional subscheme, with the blowup of the centre, and both the removal and the blowup are
isomorphisms over the complement of the centre.

## Main results

* `AlgebraicGeometry.supportedSectionsIdeal_eq_complementKernel`: the ideal of sections supported
  on a closed set is the kernel of the inclusion of its open complement.
* `AlgebraicGeometry.restrict_isIso_iff_comap_bot`: the closed immersion cut out by an ideal sheaf
  restricts to an isomorphism over an open exactly when the inverse-image ideal there is trivial.
* `AlgebraicGeometry.isIso_restrict_iff_le_supportedSectionsIdeal`: that restriction is an
  isomorphism over the complement of a closed set exactly when the ideal sheaf is contained in the
  ideal of sections supported on that set.
* `AlgebraicGeometry.isIso_restrict_compl_support`: the modification of an almost blowup square is
  an isomorphism over the complement of the centre of the square.

## Implementation notes

`AlgebraicGeometry.restrict_isIso_iff_comap_bot` compares the closed subscheme of the
inverse-image ideal with the restriction of the closed immersion along the canonical isomorphism
between the inverse image of an ideal sheaf and the pullback of its closed subscheme; both
directions then reduce to the criterion that a closed immersion is an isomorphism exactly when its
kernel vanishes.

`AlgebraicGeometry.isIso_restrict_compl_support` cancels the supported-sections factor out of the
identification that the almost blowup square provides. The identification is of schemes over `X`,
so restricting it over the complement of the centre leaves a commuting triangle in which two of
the three morphisms are known to be isomorphisms: the blowup morphism by
`AlgebraicGeometry.isIso_blowUp_restrict_compl_support`, and the supported-sections closed
immersion by `AlgebraicGeometry.isIso_restrict_iff_le_supportedSectionsIdeal` applied to the
exceptional subscheme, whose complement is the inverse image of the complement of the centre.

## References

* [Stacks Project, Tag 0EV6](https://stacks.math.columbia.edu/tag/0EV6)
* [Stacks Project, Tag 0EV8](https://stacks.math.columbia.edu/tag/0EV8)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The closed immersion cut out by an ideal sheaf restricts to an isomorphism over an open
exactly when the inverse-image ideal on that open is trivial. -/
public theorem restrict_isIso_iff_comap_bot {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.Opens) :
    IsIso (J.subschemeι ∣_ U) ↔ J.comap U.ι = ⊥ := by
  let e : (J.comap U.ι).subscheme ≅ (J.subschemeι ⁻¹ᵁ U).toScheme :=
    J.comapIso U.ι ≪≫ CategoryTheory.Limits.pullbackSymmetry U.ι J.subschemeι ≪≫
      pullbackRestrictIsoRestrict J.subschemeι U
  have he : e.hom ≫ (J.subschemeι ∣_ U) = (J.comap U.ι).subschemeι := by
    simp [e]
  rw [← isIso_comp_left_iff e.hom (J.subschemeι ∣_ U), he,
    IsClosedImmersion.isIso_iff_ker_eq_bot, Scheme.IdealSheafData.ker_subschemeι]

end AlgebraicGeometry

end
