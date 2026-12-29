# Correction on the enlarged torus and on its adelic classes

`TorusResolution.enlargedCorrection` proves `EnlargedCorrectionStatement`.
Apply `AdelicPair.extend_torus` separately to each first correction, using
`Alignment.Correction.center` to check vanishing. The resulting family is
locally constant. Indeed, two extensions of the same correction agree on every
geometric point by `AdelicPair.exists_torus_part`, so `hom_ext_geom_torus`
identifies the homomorphisms.

For the second identity choose an original torus part of a geometric point.
Its Galois translates are parts of the translated points, and the part has
the same quotient coordinate. This reduces the identity on geometric points
to `Alignment.Correction.secondZ`. The proof of `enlarged_second` applies
`action_atWide_of_geom` to this geometric identity, thereby proving the identity
on geometric adeles without having to choose a global part there.

Finally, compose the Galois action on the input with the new map on classes.
This map is well defined since geometric homomorphisms preserve diagonal points.
Local constancy follows from local constancy of the family and of the orbit of
an adelic representative. Restricting along the cover and `P.incl` recovers
`φ.U` by the defining formula of `Induces`. Projecting the second identity to
classes gives the required formula with `φ.W`.
