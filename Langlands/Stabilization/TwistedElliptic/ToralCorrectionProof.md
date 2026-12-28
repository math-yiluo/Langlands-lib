# Extending the correction to classes of the ambient torus

`TorusResolution.toralCorrection` proves `ToralCorrectionStatement`.
The proof constructs the homomorphism at \(\sigma\) by applying Galois
on adelic classes and then the map induced by `B.Z σ`. The latter
descends because `atWide_diagonal_mem` sends diagonal points to diagonal
points. For a fixed representative the orbit map is locally constant, as
is the family `B.Z`, giving local constancy on classes. Naturality of
Galois action for the covering map and the `U` clause of `Induces`
identify the restriction to covering torus classes.

The remaining identity involves the correction `W`. First,
`action_atWide_of_geom` checks a proposed Galois conjugate of a torus
morphism on geometric points. The base change equivalences turn this
into a check on rational points over the algebraic closure. Smoothness
of the domain gives reducedness there, so the rational point check
identifies the morphism with the descent conjugate. The compatibility
`action_wideTransport_of_eq` then gives the equality on geometric
adelic points.

Apply this to `B.Z τ`, using the morphism given by `B.Z (σ * τ)` divided
by the product of `B.W σ τ` composed with the quotient map and `B.Z σ`.
`Correction.secondZ` verifies the geometric identity. Evaluating at the
Galois translate by \(\tau\) gives `secondZ_wide`. Projecting to classes
and using the `W` clause of `Induces` proves the second identity of
`ToralExtension`.
