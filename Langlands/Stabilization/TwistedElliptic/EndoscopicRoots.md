# Root orbits and the geometric endoscopic character

The definitions follow Labesse, *Stable twisted trace formula* (2004),
§II.2, p. 485, and §II.4, pp. 493–495. They apply to an admissible torus
in a quasi-split chart over a characteristic-zero field. The parameter
`κ : T.DualPoint` is any Galois-invariant character of the cocharacters
of $U=T_{\rm sc}^{\theta}$. For an elliptic endoscopic pair over a number
field this includes `EndoscopicPair.kappaBar`.

## Lattices and orbit sums

`GeometricRoot.pairs` reads the pairs from `IsRootDatumOf` over the
algebraic closure. That predicate requires the actual torus pairing,
nonzero adjoint weights and reflections realized by normalizer points.
`EndoscopicTorus.Root` lifts the coroot of such a pair to $T_{\rm sc}$.
The orbit length is the minimal period of the action on the root. The
root action uses pullback by the inverse twist and the coroot action
uses composition with the lifted twist. `OrbitRoot` records the two
factorizations
$$
 N\alpha\circ q=\sum_{i=0}^{\ell_\alpha-1}\theta^i\alpha,
 \qquad j\circ N\check\alpha=
 \sum_{i=0}^{\ell_\alpha-1}\theta^i\check\alpha,
$$
where $q:T\to T_\theta$ is the conorm and $j:U\to T_{\rm sc}$ is the
inclusion. `projected` is $q\circ r\circ\check\alpha$, with
$r:T_{\rm sc}\to T$.

Restriction is evaluated on $U$ via $rj$. This uses the derived part
of the fixed torus. Roots vanish on the central torus, and pulling back
along the central isogeny from the simply connected cover preserves the
equalities of restricted roots. In these coordinates `Short` means that
twice the restriction is a restriction (type 2), and `Long` means that
half the restriction is a restriction (type 3). All other roots have
type 1. Write $d=2$ for type 2 and $d=1$ otherwise, and
$\epsilon=-1$ for type 3 and $\epsilon=1$ otherwise.

## The two selections

With $v=\kappa(N\check\alpha)$ the formulas are

| Set | Pair | Selection |
| --- | --- | --- |
| `endoPairs` on $T_\theta$ | $(dN\alpha,q r\check\alpha)$ | $v=\epsilon$ |
| `prePairs` on $U$ | $(\alpha_{\rm res},dN\check\alpha)$ | $v=-1$ for type 2, $v=1$ for types 1 and 3 |

`preCoroots` also describes the second coordinates directly, as
$N\check\alpha$ when $v=1$ or $2N\check\alpha$ when $v=-1$ and the type
is 2 or 3. The integral span `preLattice` retains any finite index in
its saturation. This is the lattice used to form the torus $T_{\bar\kappa}$
in §II.4.

`EndoscopicRootsStatement` asks for uniqueness and existence of the
coroot lifts and orbit factorizations, positivity of the periods,
exclusion of simultaneous types 2 and 3, and the pairing two in both
normalizations. It also asserts that both selections give finite reduced
root data with the geometric pairing, are Galois stable and that the
second coordinates of `prePairs` give exactly `preCoroots`. The
pre-endoscopic datum here is on the covering torus $U$. The statement
does not assert a realization of the whole quasi-connected group.

The module proves `prePair_mem` by the two selection cases. It proves
`preCoroot_value`, `prePair_value` and `preLattice_value` directly, since
$(-1)^2=1$ and the kernel of the character written additively is a
submodule. Given the system properties, `preLattice_stable` uses stability
of the pairs on generators, then the universal property of their span.
