# Transport through the torus of a preserved pinning

`admissibleTorusTransport` proves `AdmissibleTorusTransportStatement` with
its premise `FixedWeylStatement`.

The reference torus comes from the compatible pinning in the quasi-split
chart. The pinning isomorphism preserves the negative Borel subgroup and
the pinning torus. The torus inclusion over the base field becomes the
pinned inclusion up to source isomorphism. Reflection of closedness and
maximality along the algebraic closure therefore gives an admissible torus,
to which `endoscopicTorusModel` applies.

Let \(A\) be the torus of the given pair and \(B\) the geometric image
of the reference model \(S\). `pair_range` identifies this image with
the torus of a pair preserved by the twist. Its Galois invariance and
that of \(A\) allow `preservedPairTransport` to supply \(y\) with
\(yBy^{-1}=A\), \(y^{-1}q\theta(y)\in B\), and twist-invariant normalizer
classes for \(n_\sigma=y^{-1}\sigma(y)\).

By `endoscopicTorusGeometric` and `fixedWeylCorrection`, there is a
twist-fixed \(x\) with \(c_\sigma=n_\sigma\sigma(x)^{-1}x\in B\).
The normalizer class gives a `Carries` action on the conorm target.
Composing with the trivial action of \(c_\sigma^{-1}\) realizes the same
action by \(c_\sigma^{-1}n_\sigma=x^{-1}\sigma(x)\).
Consequently `MarkedIndex.descends` and the model theorem yield an
endoscopic torus \(Y\) with geometric image \(xBx^{-1}\).
The proof checks this last equality by evaluating the equal subgroup
functors on points of the algebraic closure.

Finally take \(d=yx^{-1}\). The twisted conjugate by \(d\) is
\(x(y^{-1}q\theta(y))x^{-1}\) and the Galois discrepancies are
\(xc_\sigma x^{-1}\). Both lie in the image of \(Y\), which conjugation
by \(d\) takes onto \(A\).
