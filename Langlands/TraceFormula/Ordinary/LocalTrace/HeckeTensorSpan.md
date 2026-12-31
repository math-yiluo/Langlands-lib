# Spanning product Hecke tests by elementary tensors

Let $G$ be a totally disconnected locally compact Hausdorff topological
group and $Z$ a central subgroup, with its normality instance. Let
$\omega,\eta$ be smooth unitary characters of $Z$. The central Hecke tests
on $G\times G$ for $\omega\times\eta$ are spanned over $\mathbb C$ by
`heckeTensor` applied to the single-copy tests. For $\eta=\omega^{-1}$,
`mem_of_heckeTensorConj_mem` shows that any submodule containing all
$f\otimes\overline g$ for $f,g$ of character $\omega$ contains every product
test. The inverse character is taken twice when conjugating the second
factor back.

Here is the direct argument using the test spaces of `Products` and the
compact open invariance theorem of `Nonarchimedean`. Given a product test
$h$, fix one coordinate. The resulting row `heckeRow` or column
`heckeColumn` is locally constant and has the required equivariance by
restriction. Its projected support is closed and lies in the image of the
appropriate projection of a compact set supporting $h$ modulo $Z\times Z$.
This gives compactness on the quotient.

For `finite_hecke_rows`, let $K$ be a compact open subgroup of the product
under which $h$ is bi-invariant. Cover the first projection of this compact
supporting set by the open sets $\{x:(xa^{-1},1)\in K\}$. A finite subcover
and equivariance show that each nonzero row is a multiple of a row at one
of the finitely many chosen $a$.

Induct on this finite set. To remove a nonzero row at $a$, choose $y_0$
with $h(a,y_0)\ne0$ and subtract the tensor
$$
 (x,y)\longmapsto h(a,y_0)^{-1}h(x,y_0)h(a,y).
$$
This kills the chosen row and preserves every proportionality between rows.
For a zero row the same step uses coefficient zero. With no representatives
left the residual test vanishes. This proves `mem_of_heckeTensor_mem` and
hence `span_heckeTensor`.
