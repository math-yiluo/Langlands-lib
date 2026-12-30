# Adjoint tests on the norm-one adelic group

For the ordinary Hecke tests restricted to the norm-one group of a connected
reductive group, `TestCompacts.adjointTest` gives the test
$g^*(x)=\overline{g(x^{-1})}$. The pointwise formula `adjointTest_apply`
shows independence of the choice of ambient lift.

On a lift, the smooth compact test is supplied by `adjointCompactTest`.
Inversion interchanges the two archimedean bounds and conjugation sends
their common coefficient space to a finitely generated subspace by a
semilinear map. Inversion also exchanges left and right invariance under the
same finite level. The ambient central subgroup here is trivial.

`InducingSections.action_adjoint` moves the inner product through the strong
integrals, changes variables by inversion and uses unitarity of the action.
For `SectionFamily.adjoint_action`, the right invariance in `SpectralMeasures`
together with left invariance gives the required inversion invariance. Thus
the adjoint of the test operator is realized by the same test $g^*$ at every
relative twist. This derived fact lets one control the adjoint images in the
trace integrals of Arthur, *A stable trace formula I. General expansions*,
§3, pp. 47–49, (3.14)–(3.15).
