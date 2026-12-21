# Affine coordinates for matrix groups and their translates

The regularity requirement in `TwistedBarred` uses the coordinates of a
matrix and its inverse as in `MatrixRegular`. To check it on a group made
up of two cosets, one can first check regularity separately on each coset.
This module develops the affine description needed for this argument.

For $x\in\mathrm{GL}_n(\mathbb C)$, `matrixCoords x` records the entries of
$x$ at the indices $(\mathrm{true},i,j)$ and those of $x^{-1}$ at
$(\mathrm{false},i,j)$. The set `matrixLocus S` is the image of $S$ under
this injection. Left and right translations by fixed matrices give
polynomial substitutions in these coordinates by `matrixCoords_translate`.
The inverse coordinates transform in the opposite order.

For an algebraic subgroup $G$, `Algebraic.locus_translate` proves that
`matrixLocus` of $Gg$ equals the zero set of its vanishing ideal. In fact,
any point of this zero set is a pair $(X,Y)$ satisfying $XY=YX=1$ entry by
entry. Thus $X$ is invertible. Pulling each defining equation of $G$ back
by right translation by $g^{-1}$ shows $Xg^{-1}\in G$. The special case
$g=1$ gives `Algebraic.locus`.

Suppose $E=G\cup Gg$ with $g\notin G$. The two affine loci are disjoint.
If the sum of their vanishing ideals were proper, a maximal ideal containing
it would give a common complex point by the Nullstellensatz. Choose
$a+b=1$ with $a$ vanishing on the first locus and $b$ on the second.
Given polynomials $p,q$ for a function on the two respective pieces,
`MatrixRegular.of_cosets` exhibits $bp+aq$ as its global polynomial.
