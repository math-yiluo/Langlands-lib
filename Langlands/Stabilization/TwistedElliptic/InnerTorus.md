# Identifying toral kernels across an inner form

`EndoscopicTorus.InnerTorusAlignment` compares the marked torus resolution
with a resolution of the stable centralizer of a rational elliptic point
on a twisted inner form. It uses isomorphisms of the three tori over the
number field that commute with the maps
\(T_{\mathrm{sc}} \xrightarrow{r} T \xrightarrow{v} V\). It also requires
that the ambient embeddings, after identification by the torus isomorphism
and the inner form, be conjugate over the algebraic closure. This is a
hypothesis on the choice of tori. The file makes no existence assertion.

The construction adapts the common terms of `EndoscopicTorus.Alignment`
to different ambient groups. It gives the following parts of the
character comparison used by `MatrixPairing.formRestrictionOfKernels`.

* `TorusResolution.kernelIsoOfSquare` uses `CommGroupScheme.kernelLift`
  for the square and its inverse. Uniqueness of maps into a kernel gives
  the two inverse identities. Applied to the square for \(v\), this
  gives `kernelIso` over the ground field, including the components.
* `kernelCharacters` pulls rational characters back by the inverse
  isomorphism. For the ambient formula, `ambient_restrict` checks an
  equality after the injective scalar extension of rational characters
  to the algebraic closure. `MarkedCharacters.innerEquiv_spec` identifies
  the transferred character there. Conjugation disappears on characters,
  leaving the original restriction.
* `kernelCharacters_restrict` composes this equality with the inclusion
  of the full kernel and uses `toralPartι_comp` to factor restriction
  through the stable centralizer.
