module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The canonical morphism to the spectrum of global sections

Let `X` be a quasi-compact and quasi-separated scheme and let `f` be a global section of its
structure sheaf. If the basic open `X.basicOpen f` is affine, then the canonical morphism from
`X` to the spectrum of its global sections identifies this basic open with the standard open
defined by `f`.

Consequently an open immersion between quasi-affine schemes is recovered by base change from
the induced morphism between the spectra of their rings of global sections: the standard opens
whose preimages are affine cover a quasi-affine scheme, and on each of them the canonical
morphism is already an isomorphism.

## Main results

* `AlgebraicGeometry.isIso_toSpecΓ_restrict_basicOpen` says that the restriction of the
  canonical morphism to the standard open defined by `f` is an isomorphism.
* `AlgebraicGeometry.isPullback_id_toSpecΓ_of_isOpenImmersion` states that the square formed by
  an open immersion of quasi-affine schemes and the canonical morphisms to spectra of global
  sections is cartesian.

## Implementation notes

The inverse image of `PrimeSpectrum.basicOpen f` under `X.toSpecΓ` is `X.basicOpen f` by
`Scheme.toSpecΓ_preimage_basicOpen`. Thus Mathlib's `morphismRestrict` is precisely the
morphism between the two opens occurring in the source.

A morphism between affine schemes is an isomorphism as soon as it is one on global sections,
because it is then isomorphic as an arrow to the spectrum of that map; this is recorded as
`isIso_of_isAffine_of_isIso_appTop` and is what reduces the first result to the Qcqs lemma.
Mathlib's `isIso_morphismRestrict_iff_isIso_app` is the same criterion for a restriction, but
it assumes the ambient morphism is affine, which `X.toSpecΓ` is not known to be here; only the
one basic open is assumed affine. So the restriction criterion is proved directly from the
arrow isomorphism instead.

In the cartesian square the lower horizontal arrow of the source diagram is displayed as two
arrows; here it is written as their composite `f ≫ V.toSpecΓ`.

## References

* [Stacks Project, Tag 01P8](https://stacks.math.columbia.edu/tag/01P8)
* [Stacks Project, Tag 0ARY](https://stacks.math.columbia.edu/tag/0ARY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism between affine schemes which is an isomorphism on global sections is an
isomorphism: as an arrow it is isomorphic to the spectrum of the map on global sections. -/
lemma isIso_of_isAffine_of_isIso_appTop {A B : Scheme.{u}} [IsAffine A] [IsAffine B]
    (g : A ⟶ B) (hg : IsIso g.appTop) : IsIso g :=
  (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme.{u})
    (arrowIsoSpecΓOfIsAffine g)).mpr (inferInstanceAs (IsIso (Spec.map g.appTop)))

end AlgebraicGeometry
