# A change of basis for Galois conjugates

The construction in `InnerMatrixDescent` comes from the problem of matching
matrix representations across an inner twist. Pulling a representation
across a geometric isomorphism can make its Galois transforms agree only up
to conjugation. The following argument makes a positive number of copies
equivariant by one change of basis. It works for any matrix-valued function.

## The matrix identity

For distinct labels \(v_i\) in a field \(K\), let \(V_{ij}=v_i^j\) with
columns numbered from zero. Given \(U_i\in\mathrm{GL}_n(K)\), define
\[
 W=I_n\otimes V,\qquad
 T=W^{-1}\operatorname{diag}_i(U_i).
\]
These are `change` and `intertwiner`, with `blocks` supplying the diagonal
factor. The Vandermonde determinant proves invertibility of \(W\). With
\(M(A)=T(A\otimes I_m)T^{-1}\), `intertwiner_mul` gives
\[
 W M(A)=\operatorname{diag}_i(U_i A U_i^{-1}) W .
\]
Suppose a field endomorphism sends \(v_i\) to \(v_{p(i)}\) and sends the
conjugate block for \(A\) at \(i\) to the conjugate block for \(B\) at
\(p(i)\), with \(p\) a permutation. Applying the endomorphism to the
displayed equation permutes the rows of \(W\) and both indices of the
diagonal matrix. The inner permutations cancel in the product. Cancelling
the transformed \(W\) now gives `map_intertwiner_conj`, saying that \(M(A)\)
maps to \(M(B)\).

## Choosing labels and blocks

In `exists_equivariant_copies`, let \(K\) be algebraically closed over a
field \(F\) of characteristic zero. Write \(\Gamma=\operatorname{Aut}_F(K)\).
On a \(\Gamma\)-set \(X\) suppose \(r:X\to M_n(K)\) satisfies
\[
 \sigma(r(x))=u_\sigma r(\sigma x)u_\sigma^{-1}
\]
with \(u_\sigma\) invertible and equal to \(u_1\) in a Krull neighbourhood
of the identity. The conclusion is \(\sigma(M(r(x)))=M(r(\sigma x))\)
for some positive \(m\) and some \(T\) as above.

Choose a finite intermediate field \(E\) whose pointwise stabilizer lies
in the neighbourhood. The equation at the identity shows that \(u_1\)
centralizes every value of \(r\), so \(r\) is equivariant on that stabilizer.
In `exists_labels`, take the labels to be the orbit of a primitive element
of \(E/F\). The orbit is finite since its elements come from embeddings
of \(E\), and it contains the primitive element. Choose lifts \(g_i\)
giving these labels. For the permutation \(p\) induced by \(\sigma\),
the element \(g_{p(i)}^{-1}\sigma g_i\) fixes the primitive element and
hence \(E\).

Take \(U_i=u_{g_i}\). The \(i\)-th conjugate block for \(r(x)\) equals
\(g_i(r(g_i^{-1}x))\). Applying \(\sigma\) and using equivariance for
\(g_{p(i)}^{-1}\sigma g_i\) gives the block at \(p(i)\) for \(r(\sigma x)\).
The matrix identity applies. This use of the pointwise stabilizer avoids
any cocycle hypothesis on the \(u_\sigma\).
