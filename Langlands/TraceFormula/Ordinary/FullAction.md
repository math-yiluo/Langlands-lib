# Full local action and the product extension

In the setting of `HeightProduct`, let $s$ be a splitting height section,
$R$ a strongly continuous action on the height subgroup with the given
central character, and $\tau$ a full twist. To evaluate the local operator
on a product extension of a test, as motivated by the passage to relative
twists in Arthur, *A stable trace formula I*, §3, pp. 48–49, define

$$
  \pi_\tau(g)=\tau(g) R(x),\qquad g=s(Y)x.
$$

`full` is a representation since projection to $x$ is a homomorphism.
It restricts to $R$ because the twist is trivial there. The split points
act by the twist alone. These two properties determine the representation
by the product decomposition. The construction preserves strong continuity
and, when $R$ preserves norms, so does `full`.

For a test $f$, vectors $u,v$ and the bump $b$ from `HeightCutoff`, `kernel`
is the matrix integrand with the scalar test $b(Y)f(x)$ at $s(Y)x$. Here
$x$ represents a point $q$ in the quotient of the height subgroup by the
local centre. `kernel_eq` factors it as

$$
  \tau(s(Y))b(Y)\, R.\mathrm{matrix}(f,u,v)(q).
$$

In particular this expression is independent of the representative. For a
complete representation space, `kernel_integrable` proves absolute
integrability for the product of Euclidean volume in the scaled height
coordinates and the local quotient measure. The first factor is continuous
and compactly supported and the second is integrable by the central lift
argument in `SectionAction`. `integral_kernel` evaluates the iterated
integral as the cutoff at $\tau$ times the integral of the quotient matrix,
using the height section character identity.
