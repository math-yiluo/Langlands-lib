# Descending the ambient torus and its covering torus

The two descent lemmas concern the tori of a rational resolution `R` and an
endoscopic torus `T`. They give the isomorphisms in the direction from `R` to
`T`, so their inverses have the orientation used in `Corrected.Marking`.

`descend_torus` assumes the equality of images and torality of the translated
cochain obtained by `toral_transport`. Equality of the smooth closed subgroups
over the algebraic closure follows by testing their points. Thus the ambient
transport restricts to an isomorphism of geometric tori. The discrepancy of the
transport is conjugation by the cochain. Since both the cochain and the
transported torus elements lie in the same commutative group, conjugation is
trivial there. `MarkedIndex.descent_iso` now gives the rational isomorphism.

For `descend_cover`, lift the ambient geometric isomorphism to the simply
connected derived covers by `HasseChart.lift_iso`. The covering tori are full
inverse images of the ambient tori. Taking inverse images of the ambient square
therefore restricts this lift to a geometric isomorphism of covering tori.
Composing with the inclusion on the endoscopic side verifies its projection
square. That square has rational maps on the other three sides. On geometric
points it follows that every Galois conjugate of the lift has the same composite
with the covering projection. `WeylCorrection.cancel_cover` cancels this
projection on torus homomorphisms. The resulting invariance gives descent by
`MarkedIndex.invariant_iso`, and faithfulness of base change gives the square
over the number field.
