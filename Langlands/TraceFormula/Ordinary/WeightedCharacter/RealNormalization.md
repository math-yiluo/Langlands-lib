# Real normalization on a parameter space

Let $V,W$ be complex normed spaces and $J,J'$ be linear maps in opposite
directions, depending on a point of $X$ in domains $\Omega,\Omega'$,
respectively. Fix a map $z:E\to X$ from a real normed space and a complex
weight $w$ on $E$. `RealNormalization` means that a real analytic function
$c:E\to\mathbb C$ has real values and $c^2=w$, and that a family $N$ of
surjective complex linear isometries $V\to W$ satisfies
$$
 N(x)=c(x)J(z(x)),\qquad N(x)^{-1}=c(x)J'(z(x))
$$
on the respective inverse images of the domains. Each column of $N$ and
of its inverse must be real analytic everywhere on $E$.

In `RealNormalizationStatement`, $X$ is the unramified character space,
$\chi:Y\to X$ and $q,m,d$ are as in `TorusNormalization`. Assume that
normalization and take any $f:E\to Y$ for which all character evaluations
of $z=\chi\circ f$ are real analytic. There exist $c,N$ giving a real
normalization with weight
$$
 w(x)=q(z(x))^2\,m(z(x))/d(z(x)).
$$
The zeros of $c$ are precisely the zeros of $q\circ z$.

This is a derived change of phase for comparing operators composed with
positive Haar factors. The residual phase has an analytic square root on
the real vector space. The construction allows sign changes across zeros
of the clearing product. No descent of the square root to $Y$ is asserted.
