# Galois discrepancy of a marked matrix comparison

`MatrixPairing.discrepancy_mem` proves the Galois part of `PreIndex.Related`
for the isomorphism on points supplied by a marked equivalence. The two
matrix data have a common ambient cocycle and the two models have the same
Weil projection. The result is an internal comparison between the action
of the extension in Kottwitz–Shelstad (§2.1, pp. 17–18 and §7.1,
pp. 105–106) and the discrepancy condition of Labesse (Definition IV.3.1,
pp. 517–518). The proof works with geometric tori and the actual groups
of matrices over the Weil group.

## Lifts on the two tori

For a realization of an extension over $W$ and a maximal torus choice,
`MatrixRealization.LiftsAction` says that $(g,w)$ belongs to the extension
and conjugation by $g$ acts on the embedded dual torus by precomposing
with $\sigma^{-1}$ on the cocharacter lattice. In `exists_liftsAction`,
suppose $w$ admits a lift and the projected inverse acts like
$\sigma^{-1}$. The conjugation by a given lift agrees on the kernel with
that of a matrix $c$ above the projection of $w$ in the Galois model.
The dual embedding supplies a matrix $d$ in the same fibre acting on the
torus as prescribed. Then $dc^{-1}$ belongs to the common kernel. Left
multiplication by it corrects the original lift without changing $w$.

In `simultaneous_lifts`, the two torus actions have open kernels. The
inverse images of these kernels under $\tau\mapsto\sigma\tau^{-1}$ have
an open intersection containing $\sigma$. Density supplies one $w$ with
projection in the intersection. Both extensions split, so the preceding
construction applies to each of them above this same $w$.

## From a pair of lifts to a Weyl element

Take the isomorphism $e$ of the marked tori and a matrix $x$ witnessing
`SectionMatch` via `sectionMatch_iff`. If $g,h$ are the simultaneous lifts,
the formula for dual pullback along $f=\sigma(e)$ shows that
$y=h x g^{-1}$ aligns the marks for $f$. Thus $xy^{-1}$ acts on the target
dual torus by pullback along $f\circ e^{-1}$. It lies in the target kernel
because $(xgx^{-1},w)$ and $(h,w)$ lie in the target extension. The
normalizer comparison `weyl_iff` now puts the action of $e\circ f^{-1}$
on geometric points in the endoscopic Weyl group.

`markPoints_conj` uses scheme descent to show $f(\sigma a)=\sigma(e(a))$.
Indeed descent of a point commutes with a morphism after transporting that
morphism, and `geomEquiv` identifies descent with the Galois action. The
resulting action of $e\circ f^{-1}$ is exactly `PreIndex.discrepancy`.
Combining this with `MatrixPairing.matchesRoots`, `MatrixPairing.related`
proves the geometric relation **assuming** an ambient transporter inducing
`markPoints e`. No preservation of the cohomological character is assumed
or concluded by this argument.
