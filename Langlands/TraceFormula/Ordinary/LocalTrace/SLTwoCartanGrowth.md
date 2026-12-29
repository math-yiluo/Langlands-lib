# Bounding a Cartan ball by translates of a width ball

For a uniformizer $\pi$ of a nontrivially normed, locally compact ultrametric
field, `Uniformizer.cartanBall` at $n\in\mathbb N$ is the Cartan cutoff for
parameter $n\ell$, where $\ell=-\log\|\pi\|$. Thus the radius is
$\|\pi\|^{-n}$. For the integral subgroup $K$ of $G=\mathrm{SL}_2(F)$ and
any Haar measure $dg$, `measure_cartanBall_le` gives

$$
 dg(\operatorname{cartanBall}(n)) \le (2n+1)\, dg(K)\, |\pi^{-2n}|_F.
$$

This internal estimate follows from the height slice volume computation of
`SLTwoWidthVolume`. For a matrix in the ball, its inverse has the same radius,
so the logarithms of both row norms of the inverse are at most $n\ell$.
Their sum is the nonnegative quotient width. Hence the first logarithm is
also at least $-n\ell$ and the width is at most $2n\ell$.

The first logarithm lies in the height lattice. For its value $k\ell$, multiply
the matrix on the right by the inverse diagonal element associated to $\pi^k$.
The new representative has inverse of lower height zero and represents the same
quotient point. There are at most $2n+1$ possible choices of $k$. Right
invariance, subadditivity and the exact width volume formula at $\pi^{-2n}$
give the stated bound.
