# Canonical transport on the abelianized pre-endoscopic complex

`endoscopicTransport` proves `EndoscopicTransportStatement` by applying
`endoscopicTransport_of_comparison` in `EndoscopicWeylStability`.
For good pre-indices \(I,J\) and a comparison \(w\) satisfying
`I.Related J w`, the resulting continuous group isomorphism
\(C_w\) identifies the degree-zero adelic class groups `I.Space` and
`J.Space`. The condition `Canonical` requires every induced transport
for \(w\) to give this same map on classes.

## Construction

The comparison theorem `endoscopicWeyl` supplies the ambient Weyl
containment. The Galois stability of the root pairs gives stability
of the generated Weyl subgroup by conjugating its reflections. Together
with root matching, this shows that every endoscopic Weyl element relates
its index to itself. For any such element, `weylTrivial` identifies the
map on classes of every induced transport with the identity.

For a general related comparison, `geometricLift` gives a lift,
`correction` gives a correction for each lift, and `induced` gives a
cochain transport for each correction. Apply this construction in both
directions, using the inverse lift for the reverse comparison. Write
\(f\) and \(g\) for the maps on degree-zero classes. By
`endoscopicComposition`, the composites of the cochain transports are
induced for the composite comparisons. `CoeffComplex.Transport.onH0_comp`
identifies their maps on classes with \(gf\) and \(fg\).
Both comparisons are identities and hence Weyl elements, so both maps
are identities by `weylTrivial`. The two group homomorphisms are
continuous by `endoscopicTransportContinuity`, giving the required
continuous group isomorphism.

## Independence and functoriality

The argument in `endoscopicTransport_of_related` in
`EndoscopicTransportReduction` works with arbitrary induced transports.
Keeping \(g\) fixed and changing the forward choices gives
\(gf'=1\), whence \(f'=fgf'=f\). Likewise every reverse transport
induces the inverse of the canonical map.

For a second related comparison \(v\) from \(J\) to \(K\), let \(h\)
be the map induced by any choices for \(v\circ w\). Compose this
transport on the source side with one for \(w^{-1}\), and on the target
side with one for \(v^{-1}\). The resulting comparison is the identity
of \(J\). Applying composition twice and Weyl triviality gives
\[
 C_v^{-1}\, h\, C_w^{-1}=1.
\]
Thus \(h=C_v C_w\), as required for the composition clause of
`PreIndex.Functorial`.
