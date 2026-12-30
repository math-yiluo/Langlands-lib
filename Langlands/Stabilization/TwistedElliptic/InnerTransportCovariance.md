# Covariance of the transported stabilizer measure

`Enlargement.Inner.IsTransport.map_conjugate` proves the change of
representative needed by `Inner.exists_measures`. Suppose that
\([x']=[x\psi_1(h)]\), where \(\psi_1\) denotes `Y.wide` after extension
of adelic points. For a continuous group isomorphism of the two stabilizers
with formula \(a\mapsto h^{-1}a h\), the pushforward of any measure
satisfying `Y.IsTransport x` satisfies `Y.IsTransport x'`.

The proof extends the calculations of `TraceDensityConjugation` to
conjugate subgroups which can be different. Write \(g=h^{-1}\).
`conjugateBetween` restricts conjugation by \(g\) to a homeomorphism.
The same membership equivalence holds on the subgroups supported at a
single place and on those supported outside a finite set, since the
additional conditions are kernels of evaluation homomorphisms.

`Chart.conjugateTo` uses the transported parameter map and conjugates the
matrix derivative entry by entry. The tangent matrices are then conjugate
by the representing matrix of \(g\), so cyclicity of the trace preserves
the Gram matrix. The tube at the identity is the conjugate of the original
tube. These facts give `LocalRatio.conjugateTo_left` and hence
`RatioAt.conjugateTo_left` for both kinds of places, keeping all ratios
unchanged.

For the outside identification, take a geometric stabilizer point \(z\)
whose image is \(x'(x\psi_1(h))^{-1}\). At each place outside the
exceptional set, multiply the correcting point \(y_v\) on the right by the
inverse of the specialization of \(z\). The new local conjugator is then
the old one multiplied on the right by \(\psi_1(h)_v\), as required for precomposition by the inverse of
the outside homeomorphism.

The pushforward is Haar and right invariant by the group isomorphism.
`map_conjugate_val` commutes conjugation with the inclusions into the
ambient group. The ambient conjugation is a measurable embedding, so the
pushforward assigns the original mass to the conjugate of any set.
Pull a compact outside neighbourhood back by the outside homeomorphism.
`TraceDensity.box_image` identifies the entire new box with a conjugate
of the old one, while the corresponding model box is unchanged. Thus the
original limiting ratio applies with the same rational model measure.
