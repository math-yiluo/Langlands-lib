# Extension by the outside unit on actual adelic points

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§1 pp. 13–15, §2 pp. 24–25, uses $f\mapsto \dot f=f\times u^V$ to pass
from the test at $V$ to the adelic test on which the projected distribution
is evaluated. This module gives that map in `CentralFibre` for actual
adelic points of an affine group scheme over a number field.

## Domains and characters

Let $Z_0\le G(\mathbb A)$ and let $L=H_G(Z_0)$ be `heights`, written as an
additive subgroup of the real character dual. With $i_V:G_V\to G(\mathbb A)$
the insertion of local components and $G^V$ the kernel of projection to
$G_V$, `localDomain` is $H_{G,V}^{-1}(L)$. `productEquiv` restricts the
product decomposition to the points where the sum of the two heights lies
in $L$. Its target is the actual adelic `domain` of the fibre projection.
This follows from `characterLogHom_placesDecomposition`. The two central
subgroups are $Z_V=i_V^{-1}(Z_0)$ and $Z^V=Z_0\cap G^V$. The characters
are the restrictions of the given $\zeta:Z_0\to\mathbb T$.

## The map

`extend` is complex linear. By `extend_apply`, at $x=i_V(y)w$ it takes
the value

$$
 \dot f(x)=f^0(y)u^V(w),
$$

where $f^0$ is extension by zero off the local height domain and $u^V$ is
`awayUnit`. For a compact open level $K\le G^V$ and $\zeta$ trivial on
$K\cap Z^V$, this gives $\zeta(z)^{-1} f(y)$ when $w=kz$ with $k\in K$
and $z\in Z^V$, and zero off $KZ^V$. In the first case the height of
$w$ lies in $L$, since the height vanishes on $K$. The map is injective
by evaluation at $w=1$.

For $Z_0$ closed and central, suppose that $i_V(x_V)\in Z_0$ for every
$x\in Z_0$. This condition holds for the image of any adelic morphism
from an affine group scheme, by `ofPlaces_atPlaces_mem_map` applied to a
preimage and naturality at each place. `extend_mem` proves that continuous
tests of inverse central character with compact support modulo the centre
retain all three properties. It transports continuity and compact support
from the product extension via the topological group isomorphism. The
character law uses the decomposition of a central point into its two
central factors and multiplicativity of $\zeta$. These results concern
the underlying continuous tests. Archimedean smoothness, compact-type
finiteness and existence of a norm-one lift are separate questions.
