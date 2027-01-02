# Applying paired residues to the Eisenstein diagram

The last paragraph of the proof of Lemma 4.2.3 in Arthur, *The Endoscopic Classification of Representations* (2013), §4.2, p. 179, uses a sum of iterated residues and the adjoint scheme obtained by replacing $z$ by $z^\vee$. `WhittakerResidueStatement` is the following conditional specialization argument. It separates the limit calculation from existence of the residue realization in the global theory of Eisenstein series.

For $z\in\mathbb C^n$ write $z^\vee_i=-z_{n+1-i}$ with indices starting at $1$. The point $\rho_i=(n+1)/2-i$ is the Library's `GeneralLinearResidual.intervalExponent` viewed in $\mathbb C$. A `Scheme` gives finitely many nontrivial filters $p_j$ approaching $\rho$ and scalar weights $w_j(z)$. A weight can include both a factor removing poles and the coefficient in a residue sum. An iterated limit can use the image of an iterated product filter in exponent coordinates.

Let $E_z$ and $B$ be linear maps from a complex vector space $V$ to functions on $G$. `HasValues` requires linear maps $R_j$ with
$$
 \lim_{z\to p_j}w_j(z) E_z(v)(x)=R_j(v)(x),\qquad
 \sum_j R_j(v)(x)=B(v)(x)
$$
for all fixed $v,x$. `Paired` requires these data both for $(p_j,w_j)$ and for $((\cdot)^\vee_*p_j,w_j\circ(\cdot)^\vee)$, with the same $B$. It allows different summands. This is the analytic input concerning the two realizations. The hypotheses concern values on fixed sections only.

For linear automorphisms $I_z$ of $V$, `FiniteVariation` means that each $I_zv$ near $\rho$ is a finite linear combination of fixed vectors with scalar coefficients continuous at $\rho$. Suppose that for a map $\tau:G\to G$ the identity
$$
 E_z(v)\circ\tau=E_{z^\vee}(I_zv)
$$
holds for all $v$ eventually along each $p_j$. Then $B(v)\circ\tau=B(I_\rho v)$. The statement also asserts $\rho^\vee=\rho$ and convergence of the adjoint approaches to $\rho$. It neither constructs the residue schemes nor asserts that an arbitrary regularization gives a discrete automorphic representation.
