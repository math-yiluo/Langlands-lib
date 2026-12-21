# The adelic group as a product at and away from a finite set

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§1 pp. 13–15 and §2 p. 25, uses the decomposition of the adelic group to
extend a test by the unit away from $V$. Here the decomposition is derived
for any affine group scheme $G$ over a number field $F$ and any finite set
$V$ of places, including the empty set. Both finite and infinite places
are allowed.

`PlacesPoints F G V` is $G_V=\prod_{v\in V}G(F_v)$ with the product
topology. `atPlaces` is the continuous evaluation homomorphism from
$G(\mathbb A)$ to $G_V$. Its kernel `awaySubgroup` is the closed subgroup
$G^V$ of adelic points with component $1$ at every place in $V$. The map
`ofPlaces` inserts a tuple into the adeles with component $1$ off $V$.
To construct a continuous section, the proof starts at the identity and
multiplies by `ofPlace` for each new place. The coordinate identities
determine this section uniquely and prove multiplicativity, even when the
local point groups are noncommutative.

`placesDecomposition` is the isomorphism of topological groups

$$
 G_V\times G^V\longrightarrow G(\mathbb A),\qquad (y,w)\mapsto i_V(y)w,
$$

where $i_V$ denotes `ofPlaces`. The images of the two factors commute by
inspection at each place. The inverse sends $x$ to its tuple $x_V$ and
`awayPart` $i_V(x_V)^{-1}x$. The second coordinate agrees with $x$ off
$V$. For $V\subseteq S$, removing the $S$ components after the $V$
components gives precisely `awayPart` for $S$ (`awayPart_mono`).

`placesHeight` and `awayHeight` restrict the same global logarithms of
character norms to the two factors. The continuous height homomorphisms
use multiplicative notation for addition in the real character dual.
`characterLogHom_placesDecomposition` proves that their sum on the product
is the global height, so the norm-one condition is that the sum vanishes.
The second height vanishes on every compact subgroup of $G^V$ by compactness
of its image in the adelic group. No Haar measures or choices of level
enter these identities.
