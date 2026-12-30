# Coinduction and restricted products with a finite free tensor factor

Let \(k\) be a commutative ring, \(G,H\) groups, \(\varphi:H\to G\) a
homomorphism, and \(X\) a \(G\)-representation finite free as a
\(k\)-module. The two constructions here allow local detection in
cohomology for idèles tensored with a cocharacter lattice. They use the
basis coordinates of `Langlands.Cohomology.Tate.RestrictedProductNorms`.

## Restricted products

`Cohomology.IsRestrictedProduct.tensorRight` shows that if \(A\) is the
restricted product of \(P_i\) with respect to \(U_i\), then \(A\otimes X\)
is the restricted product of \(P_i\otimes X\) with respect to
\(U_i\otimes X\). Expansion in a basis of \(X\) detects equality and
membership in the integral submodule. The union of the exceptional sets
for all coordinates is finite. Conversely, one assembles a family of
integral-almost-everywhere tensors one coordinate at a time.

## The Shapiro map

For an \(H\)-representation \(M\), `Shapiro.tensorCoind` is the map
\[
  \operatorname{Coind}_\varphi M\otimes X
   \longrightarrow \operatorname{Coind}_\varphi(M\otimes\operatorname{Res}_\varphi X)
\]
adjoint to evaluation at the identity tensored with the identity of
\(X\). On pure tensors its value at \(g\) is \(f(g)\otimes gx\).
Acting by \(g^{-1}\) on the second factor recovers ordinary tensor
evaluation at \(g\), proving injectivity by expansion in the basis.
For surjectivity apply the same operation to a function in the target.
Its value at \(\varphi(h)g\) then differs from its value at \(g\) by
\(h\) acting on the first factor alone. Each basis coordinate thus defines
a member of \(\operatorname{Coind}_\varphi M\), and the assembled tensor
has the prescribed image.

For injective \(\varphi\), `isIso_tensorShapiro` combines this isomorphism
with the explicit Shapiro map in every ordinary cohomological degree.
`map_tensor_comp` computes the composite with a coefficient map. In
particular, `tensor_block_zero` shows that a class maps to zero under
the tensor of a coinduction adjoint if its restriction followed by the
corresponding local coefficient map tensored with the identity is zero.
