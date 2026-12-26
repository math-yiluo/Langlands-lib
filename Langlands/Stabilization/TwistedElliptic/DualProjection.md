# The projection index on the dual lattice

The invariant-to-coinvariant map in `ProjectionIndex` occurs in the
comparison following (6.4.14) in Kottwitz and Shelstad, *Foundations of
twisted endoscopy*, Astérisque 255 (1999), pp. 100–101. To apply this
calculation on a character lattice dual to the one defining
`Coefficient.quotientDet`, one needs invariance under transposition.
The following is a linear algebra deduction from `invariantProjection_index`
and `Coefficient.quotientDeterminant`.

Let \(X\) be finite free over \(\mathbb Z\), and let
\(E:Y\simeq X^\vee\) identify \(Y\) with the full integral dual.
Suppose the twists \(\theta,\sigma\) on \(X,Y\) satisfy
\[
 E(\sigma y)(x)=E(y)(\theta x).
\]
`quotientDet_transpose` proves that the absolute determinants of
\(1-\theta\) and \(1-\sigma\) on the rational spaces modulo their
respective fixed spaces coincide.

In detail, let \(d,e\) be adjoint endomorphisms of rational spaces \(V,W\)
under \(E:W\simeq V^*\). `quotientDualEquiv` identifies \(W/\ker e\)
with \((V/\ker d)^*\). It uses the isomorphism of the first quotient
with the image of \(e\), which \(E\) carries to the image of \(d^*\),
the annihilator of \(\ker d\). By `quotientDualEquiv_apply` the pairing
on the quotients has value \(E(y)(dx)\) on representatives \(y,x\).
Thus the induced endomorphisms are still adjoint. Conjugation and
duality preserve the determinant. The integral pairing extends to the
rational spaces by base change, and the adjoint identity for
\(d=1-\theta\), \(e=1-\sigma\) follows on pure tensors and then by
additivity. This part requires no semisimplicity.

Suppose now that \(\ker(\theta-1)^2=\ker(\theta-1)\), where the left
side means the kernel of the squared endomorphism. The quotient
determinant is positive by `Coefficient.quotientDeterminant`, hence
nonzero for the transpose too. `semisimple_of_quotientDet_ne_zero`
uses injectivity on the rational quotient to obtain the same kernel
condition on the integral lattice. Integral linear functionals detect
vanishing after rationalization because the lattice is free.

`invariantProjection_transpose` therefore gives an injection
\(Y^\sigma\to Y_\sigma\) of index `Coefficient.quotientDet ℚ θ`
after casting to the reals. `invariantProjection_index_eq` identifies
this natural number with the index for \(X^\theta\to X_\theta\).
Both indices use the full coinvariants, torsion included. An application
to a specific pair of lattices requires the integral identification
\(E\) and the displayed compatibility of the twists.
