# Casimir growth along a unitary twist axis

This lemma supplies the scalar estimate in a differentiation argument for the integrals in Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, (3.14)–(3.15). It is a deduction from the Harish-Chandra evaluation formula for the Casimir.

Write $Q$ for the inverse Cartan quadratic form of a `CartanCasimir` $B$ and $\Omega$ for its central element. A `CasimirAxis` specifies parameters $\Lambda+u(x)$ for a real linear map $u$ on a normed real space $E$ and requires $\operatorname{Re} Q(u(x))<0$ for $x\ne 0$.

`of_imaginary` constructs this datum when $u$ is injective with purely imaginary coordinates and $B$ satisfies `Nonnegative` in the chosen Cartan basis. Indeed, if a real covector $f$ has $Q(f)=0$, then $Q(g+rf)$ is real and nonnegative for each real coordinate functional $g$ and all real $r$. Its linear coefficient is twice the pairing of $g$ with the vector dual to $f$, by symmetry. The coefficient must vanish. The coordinate functionals separate vectors, so nondegeneracy forces $f=0$. Apply strict positivity to $-i u(x)$.

For finite-dimensional $E$, `exists_offset` gives a real $a$ such that
$$
  1+\|x\|\le |a-\chi(\Omega)|
$$
for every $x$ and every infinitesimal character $\chi$ with Harish-Chandra parameter $\Lambda+u(x)$. For a unit vector $y$ and $r\ge 0$, expand $r+\operatorname{Re} Q(\Lambda+u(ry))$ as the constant $\operatorname{Re} Q(\Lambda)$ plus $r\ell(y)+r^2 q(y)$, with $q(y)=\operatorname{Re} Q(u(y))$. Completing the square bounds the variable part above by $\ell(y)^2/(-4q(y))$, continuous on the compact unit sphere. The origin is treated separately, so the sphere can be empty. Finally `CartanCasimir.value` subtracts the constant $Q(\rho)$ in the shifted convention. Choosing $a$ one above the resulting bound for $\|x\|+\operatorname{Re}\chi(\Omega)$ proves the estimate.
