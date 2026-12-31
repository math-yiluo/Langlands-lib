# Central quotients with compatible strips

`CentralStripIntegrationStatement` is an internal measure-theoretic criterion
for the integration in `CentralTamagawaIntegrationStatement`. It works with
three groups $K,B,H$ and maps $j:K\to B$ and $p:B\to H$. The injective
measurable map $j$ identifies $K$ with the central kernel of the continuous
map $p$, whose image $P$ is normal. The groups carry the measurable and
topological structures specified in the statement and two-sided invariant,
s-finite measures $\kappa,\mu,\nu$.

Suppose that countable subgroups $\Delta,\Gamma,\Lambda$ map into one
another, with $j(\Delta)=\Gamma\cap\ker p$. Write

$$
U=\Lambda\vee P,\qquad D=[H:U],\qquad E=[\Lambda\cap P:p(\Gamma)].
$$

Both indices must be finite. Use fundamental domains $S$ and $R$ for the
left actions of $\Delta$ and $\Lambda$, and a strict transversal $T$ for
$\Gamma$ in $B$. Take left-invariant strips $Y,W$ for $\Gamma,\Lambda$
respectively, with $T\cap Y$ and $W$ measurable. Each coset in $H/U$ must
have a representative whose right translation preserves $W$. Assume that
for each $b\in B$,

$$
\int_S 1_Y(j(t)b)\,d\kappa(t)=c\,1_W(p(b)).
$$

If $\mu(T\cap Y)$ is finite and positive and
$D\mu(T\cap Y)=Ec\nu(R\cap W)$, then every nonnegative measurable $f$ on
$B$ has the same integral as any function on $H$ given on the image by
$g(p(b))=\int_K f(j(t)b)\,d\kappa(t)$ and zero elsewhere.

The criterion isolates the counting argument for central Tamagawa integration.
In that application the three subgroups come from rational points, the strips
from logarithms of rational characters and $c$ from the kernel strip in the
restricted character coordinates. This module states the criterion.
