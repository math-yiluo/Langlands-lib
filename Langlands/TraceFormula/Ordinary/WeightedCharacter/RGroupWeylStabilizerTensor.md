# A stabilizer term in Fourier tensor coordinates

Fix a semistandard spectral index with its unitary orbit, a representative
$A$ of the orbit and a compact Weyl lift from the index's parabolic to
itself. Suppose the conjugate inducing representation is equivalent to
$A$. `RGroup.stabilizerEquiv` first applies the actual comparison and then
transports the result back along the chosen inducing equivalence. This
gives an equivariant automorphism of the product-induced coefficient
fiber.

`RGroup.WeylStabilizerTensorStatement` uses the semistandard Weyl section
comparison data, modular normalization at every parabolic and
inversion-invariant quotient Haar measures satisfying
`SourceMeasure.IntrinsicQuotientNormalization`. It asserts four properties
of this automorphism.

* Its value on any fiber vector is the corresponding `RGroup.stabilizerTerm`.
* Under `rationalSemistandardFourierTensorEquiv`, it acts on $v\otimes\ell$
  by $f(v)\otimes g(\ell)$ for fixed linear maps on the normalized induction
  of $A$ and its smooth dual, respectively.
* It preserves the normalized coefficient map as a function on the group.
* It preserves the Hermitian product on the fiber with the inverse formal
  degree normalization.

This is an internal consequence of the tensor factorization for intrinsic
comparisons, compact duality on normalized induction and the transport
laws for the comparison and changes of inducing representative. It treats
one stabilizing lift. It makes no assertion about multiplication of lifts
or the normalization of the individual factors.
