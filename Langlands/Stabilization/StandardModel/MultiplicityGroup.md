# Pairings and simultaneous adjoints on multiplicity spaces

Arthur, *The Endoscopic Classification of Representations*, §1.4,
p. 35, (1.4.8), describes a product of orthogonal, symplectic and general
linear groups with the orthogonal factors subject to a single weighted
determinant condition. Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, §2.4, pp. 26–27, (2.4.11)–(2.4.13), has
the corresponding product with unrestricted determinants.
`MultiplicityGroupStatement` derives two properties of these matrix
models used to split the multiplicity tensors of the adjoint action.

`Shape` gives finite lists of dimensions, with half-dimensions on the
symplectic list. It assigns a nonnegative weight $w_i$ to each orthogonal
factor. Take $w_i=N_i$ in Arthur's formula and $w_i=0$ throughout for
Mok. Each general linear factor gives two slots, on a multiplicity space
and on its dual. `Equations` on a tuple of invertible complex matrices
requires

* $X_i^t X_i=1$ on the orthogonal slots and $\prod_i\det(X_i)^{w_i}=1$,
* $X_i^t J_i X_i=J_i$ on the symplectic slots, where
  $J_i=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$,
* $X_i^t Y_i=1$ on the two slots of a general linear factor.

For a family $A$ of representations of the same group, `Presents` means
that the simultaneous image of $A$ consists of exactly these tuples.
This takes the description of the centralizer in the given coordinates
as an input. It allows a kernel in the parametrizing group.

The conclusion gives `Pairings` with matrices $1,J_i,1$ respectively,
including skew symmetry of $J_i$. For every $g$ there is one $h$ with
$A_i(h)=A_i(g)^*$ for **all** slots, where $*$ is conjugate transpose.
Thus each pair of slots satisfies `MultiplicitySplitting.Closed`, even
when the determinant condition couples different orthogonal factors.
