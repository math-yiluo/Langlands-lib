# Mellin transforms with a Gaussian moment

The outside coefficients of Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10), require growth estimates for partial $L$-functions. In the Hecke character case the continuation in `Global.Hecke.ConeMellin` is expressed in terms of integrals with complex powers of a positive height $N$. Here is a sufficient condition for their finite order.

`GaussianMoment` requires integrability of $|f|\exp(c(\log N)^2)$ on the domain of integration for some $c>0$. Under the stated measurability and positivity conditions, completing the square gives

$$N^\sigma\le \exp(c(\log N)^2)\exp(\sigma^2/c).$$

Thus every absolute power moment is integrable and the Mellin transform $z\mapsto\int f N^z$ is entire by `differentiable_setIntegral_mul_cpow`. Its norm is at most the Gaussian moment integral times $\exp((\Re z)^2/c)$, which gives the required quadratic growth bound.

The height has bounded logarithm on the fundamental shell of a dyadic cone, so integrability of the character there suffices for `EntireOfFiniteOrder.shell`. The lemmas `upper` and `lower` translate the transform by $-1$ and $-2$ respectively, giving the result for the two tails of the theta integral when their Gaussian moments exist.
