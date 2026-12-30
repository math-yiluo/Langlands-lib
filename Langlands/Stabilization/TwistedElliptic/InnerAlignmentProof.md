# Alignment under an inner comparison

`innerAlignment` proves `InnerAlignmentStatement`. Given an inner comparison
with a stable model, any two resolutions in the statement admit an alignment
over the algebraic closure. This is the geometric part of the canonical
comparison. It does not require choosing a Galois correction.

`InnerComparison.subgroupIso` restricts the comparison to the stable
subgroups. `GeometricCovers.exists_of_square` then lifts the resulting
square to compatible comparisons on the two simply connected covers.
`GeometricCovers.align_stable` conjugates these comparisons so that they
identify the stable covering tori. It records the element of the target
stable subgroup that induces the change on ambient points.
`GeometricCovers.align_ambient` now identifies the ambient tori, their
preimages on the ambient covers and the quotient tori.

For the square involving the map \(r\) from the ambient covering torus,
postcompose both routes with the target ambient torus inclusion. The two
formulas `r_spec` reduce equality to the ambient cover square. For the
square involving the map \(f\) from the stable covering torus, postcompose
with the target covering torus inclusion. Here `f_spec` reduces equality
to the square of the two lifts. Both inclusions remain closed immersions
after base change and hence cancel. Applying `InnerComparison.square` to
the four resulting squares gives the required equations on geometric points,
with the recorded conjugation in the ambient equation.
