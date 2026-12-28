# Character extension at an elliptic marking

`MatrixPairing.formRestrictionOfKernels` constructs the map from integral
period forms to rational characters of the stable centralizer, with its
surjectivity, kernel and ambient restriction formula. It uses an elliptic
endoscopic torus with a matrix pairing, the marked extension hypothesis
`Extends`, a twisted inner form and a torus resolution at an elliptic point
over a number field. The comparison `e` identifies the rational characters
of the marked fixed kernel with those of the toral part of the resolution.
It must carry ambient restrictions across the inner form as specified by
`he`.

The proof derives the extension from two facts.

* On the full fixed kernel, restriction of an integral form is unchanged
  under the twist. Indeed, its difference from the twisted form factors
  through `v` by `image_v`. Consequently the sum over a twist period of
  length \(n\) restricts to \(n\) times the original character.
  `restrictFixedForm_surjective` lifts a rational character to a form
  and `twistSum_ambient` realizes this sum by an ambient rational
  character. This proves `nsmul_fixedPart`.
* For a product cover, `mem_range_iff` identifies the image of restriction
  to the toral part with the kernel of restriction to the torus in the
  simply connected cover. This last torus has a free abelian rational
  character group by `rationalCharacters_free_finite`. Thus the image
  is saturated even when the toral part has several components.

Take a positive twist period from `matrixTwist.twist_finite`. Transport
the multiple by `e` and apply `he`. The multiple extends to the stable
centralizer by restriction from the ambient group, so saturation gives
extension of the character itself. `Centralizer.resolutionCover` supplies
the product cover and its injectivity result gives uniqueness. The
inverse of the resulting bijection, composed with `e`, is the input to
`formRestrictionOfEquiv` in `PeriodRestriction`. This argument needs
no anisotropy assumption on the torus in the simply connected cover.
