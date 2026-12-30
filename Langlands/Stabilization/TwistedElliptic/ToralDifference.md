# Descending differences of stable lifts

Over a number field, let $T$ and $R$ be torus resolutions aligned by a geometric isomorphism of
ambient groups. Assume the target subgroup is a `StableModel`. Write $v$
for the quotient of the source ambient torus, $f'$ for the map of target
covering tori and $r'$ for the target covering projection.
`Alignment.factor_difference` proves that a geometric morphism $D$ from the
source ambient torus to the target stable covering torus descends through $v$
under two assumptions.

* On $\ker v$ the projection $r'f'D$ is trivial.
* On the part of $\ker v$ central in the source ambient group, $D$ itself
  is trivial.

Both tests are on geometric points. This criterion applies to a difference
of lifts of a discrepancy in `RationalTransport`. The central condition on
the correction is what allows for components of the toral subgroup.

`Alignment.factor_difference_of_divisible` gives the same conclusion for any
target resolution with geometric quotient kernel divisible modulo its
ambient central part. The alignment can cover any geometric isomorphism
of the ambient groups. Their reductivity follows from the derived covers.

## Divisibility modulo the ambient centre

`neutral_torus` identifies the centralizer in the identity component of
the stable group of the image of its maximal covering torus. Enlarge this
image torus to a maximal torus. The centralizer contains that torus and
is commutative by `commute_of_mem_coverTorusCentralizer`. Since a maximal
torus in a connected reductive group is its own centralizer, this gives
equality.

`central_neutral` uses `StableGroupTransport.stable_points_product` to write
a point of the target stable group as an ambient central point times a
neutral point. The inclusion of neutral components and
`StableModel.identityGeometricIso_hom_comp` put the latter in the identity
component of the model.

`ker_divisible_mod_center_of_product` takes just this decomposition as a
hypothesis for an arbitrary subgroup with a resolution. For a point of
the target quotient kernel, the
neutral factor still centralizes the covering torus image. It therefore
belongs to the torus just identified. Take an $n$-th root there for any
positive $n$. This root still maps to the toral subgroup, which is contained
in the ambient maximal torus. For a stable model, `ker_divisible_mod_center` therefore writes a
kernel point as an $n$-th power of a kernel point times an ambient central
kernel point.

## The two kernel tests

The alignment intertwines the quotient maps and preserves and reflects
ambient centrality by `Alignment.central_iff`. Transport the decomposition
to the source with $n$ the exponent bound for $\ker(r'f')$ from
`pow_eq_one_of_rf_eq_one`. The first test makes $D$ trivial on the power,
and the second makes it trivial on the central factor.

Finally `factor_of_geom_kernel` applies to a general fppf quotient of tori
in characteristic zero. The base changed kernel is affine of finite type,
hence smooth by Cartier's theorem. Reducedness gives equality of morphisms
from equality on geometric points. Thus the restriction to the scheme
kernel is zero. The quotient map is quasi-compact by affineness, so
`FpqcHomDescent.hom` and `FpqcHomDescent.fac` give the factorization.
