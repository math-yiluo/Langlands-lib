# Induction from a subgroup of index two

`TwoCosets H E` presents a matrix group $E$ as the disjoint union of $H$
and $Hg$ for a specified $g\notin H$. This is the extension that occurs
when the twisted parameter fibre lies outside the ordinary centralizer.
The construction below realizes induction explicitly in the coordinates
used by `MatrixRegular`.

Given $q:H\to\mathrm{GL}_m(\mathbb C)$, let $F(x)$ equal
$\operatorname{diag}(q(x),1)$ for $x\in H$ and zero otherwise. The
additional trivial line detects the second coset even for $m=0$.
`TwoCosets.induce` takes $x\in E$ to the matrix

$$
\begin{pmatrix} F(x)&F(xg)\\ F(g^{-1}x)&F(g^{-1}xg)\end{pmatrix}.
$$

The two summands of each block are indexed by $\mathrm{Fin}(m)$ and
$\mathrm{Fin}(1)$, with the whole matrix reindexed by
$\mathrm{Fin}((m+1)+(m+1))$. For $b\in E$ the identity
$$F(ab)=F(a)F(b)+F(ag)F(g^{-1}b)$$
follows by deciding whether $b\in H$. In the other case $g^{-1}b\in H$,
as follows by writing $b^{-1}$ in $Hg$. Applying the identity four times
gives the block product formula, and the identity matrix is preserved.

If $q$ is regular and $H$ is algebraic, `induce_regular` follows by
treating each translated block $F(axb)$ separately. On one coset its
entries are zero and on the other they are translates of the polynomial
coordinates for $q$ with a trivial line. `matrixCoords_translate` supplies
the substitution and `MatrixRegular.of_cosets` glues the polynomials.

On $H$ the induced representation `ordinary` is block diagonal, and
`ordinary_apply` recovers the entries of $q$ from the first block.
`ordinary_unipotent` shows that if this block diagonal matrix is unipotent
then $q(x)$ is unipotent. It restricts the nilpotence equation for the
matrix minus the identity to each successive upper-left corner.

Finally, `induce_one_mem` detects membership in $H$ using the trivial
line. If $g^{-1}(\ker q)g\subseteq\ker q$, an element of the kernel of
$q$ acts trivially in both diagonal blocks. Conversely the first block
detects $q(x)=1$. Thus `induce_kernel` identifies the two kernels in the
original ambient general linear group.
