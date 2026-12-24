# Clebsch–Gordan decomposition of the Arthur powers

Arthur, *The Endoscopic Classification of Representations*, §4.6, pp. 215–216,
Lemma 4.6.1 (especially (4.6.3)) and Corollary 4.6.2, uses the irreducible
constituents of a product of two plane powers. Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, §5.8, pp. 141–142,
Lemma 5.8.1, uses the same tensor product and diagonal parity in (5.8.9).
`ArthurTensorStatement` gives this part of the decomposition explicitly,
with the flip needed to distinguish the symmetric and alternating parts.

Assume `ArthurPowerStatement` for the concrete plane powers $V_m$, where
$m$ is the degree and $\dim V_m=m+1$. For any nonnegative $m,n$ the maps
in `Splits` give a complex linear isomorphism

$$
\bigoplus_{j=0}^{\min(m,n)}V_{(m-j)+(n-j)} \longrightarrow V_m\otimes V_n.
$$

The tensor coordinates are pairs of monomial indices. The sum of the
linear maps is bijective and each map intertwines the corresponding
`arthurHom` action with the Kronecker product for the same element of
$\mathrm{SL}_2(\mathbb C)$. For $m=n$, interchanging the indices acts
on the image of summand $j$ by $(-1)^j$. Its dimension $2(m-j)+1$ is odd.
This concerns the plane part of the standard factors. Identifying the
other tensor factors in the adjoint action is a separate step.
