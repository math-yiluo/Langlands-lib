# Endoscopic signs and fixed eigenspaces

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 225–227, proves Lemma 4.4.1 by restricting the adjoint decomposition
to the Lie algebra fixed by the semisimple representative $s$. Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, arXiv v5, §5.8, pp. 148–149, applies this argument to Lemma 5.6.1.

`EndoscopicSignStatement` first gives a matrix identity. Let $s$ preserve
a nonsingular bilinear form $J$ over $\mathbb C$. Given eigenvectors forming
a basis (`Spectrum`) with eigenvalues $d_i$, one has
$$
\det(-s)=(-1)^{\#\{i:d_i=1\}}.
$$
Eigenvalues occur with their full multiplicities. The identity includes
the zero dimensional space.

The second part gives the ordinary endoscopic comparison
$$
\varepsilon_{\psi'}^{G'}(s_{\psi'})=
\varepsilon_\psi^G(s_\psi x_s),
$$
where $x_s$ is the component of $s$. Both characters come from
`AdjointSignStatement` applied to the respective `RootNumbers` data.
`Coordinates R` indexes bases of the multiplicity spaces $\lambda_k$ for
$k$ in `R.minus`, the reduced product of Arthur p. 216, (4.6.4).
`Restriction R R' s` supplies eigenbases for the selected $\lambda_k(s)$
and an equivalence of `Coordinates R'` with the disjoint union of their
$+1$ eigenvector indices. This allows the fixed spaces to split further
on restriction. Only the aggregate index equivalence is used. Identifying
the two parameters by an endoscopic embedding and deriving the equivalence
from the fixed Lie algebra and the root numbers are left to applications.
