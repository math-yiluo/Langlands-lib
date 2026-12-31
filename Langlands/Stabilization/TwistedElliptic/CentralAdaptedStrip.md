# Compatible strips for central integration

`CentralSequence.adapted_strips` constructs source and target character
bases with two properties needed by `CentralStripIntegrationStatement`.
The target strip is stable under right multiplication by a suitable
representative of each adelic coset. The integral of the source strip
indicator along the kernel, restricted to the rational fundamental
domain, is the target strip indicator times the kernel covolume divided
by the character index.

Write $N$ for the image of restriction $X_B\to X_K$. By
`CentralSequence.character_exact` its kernel is the pullback of $X_H$.
The subgroup $N$ of a free finite-rank abelian group is free of finite
rank. Projectivity supplies a section of $X_B\to N$. The resulting map
$X_H\times N\to X_B$ is an isomorphism by exactness and injectivity of
pullback. The proof transports a product basis across this map.

The splitting extends a logarithmic functional on $X_H$ to one on $X_B$
by projection onto the first factor. Surjectivity of the character
logarithm on $B$ therefore allows correction of any coset representative
by an element of the adelic image to give a representative with zero
logarithm. Such representatives preserve the target strip.

On a fibre $k(u)x$, functoriality of the character logarithm makes the
first block of coordinates equal to the target coordinates of $\pi(x)$.
The second block consists of the coordinates of $u$ on the chosen basis
of $N$, translated by the values of the lifted characters on $x$.
Outside the target strip the fibre condition is empty. Inside it,
`StripChart.mass_translated` gives the stated mass.
