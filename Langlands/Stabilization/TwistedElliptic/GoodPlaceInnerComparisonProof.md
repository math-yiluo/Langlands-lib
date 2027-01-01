# Descending the local comparison from the given inner twist

`goodPlaceInnerComparison` proves `GoodPlaceInnerComparisonStatement`.
It uses the adjoint discrepancy already attached to the quasi-split
presentation. This choice gives control over the map on points in
`IsInnerPlaceComparison`.

## A point over a new base

`Cocycle.isTrivial_baseChange_of_torsor_point` extends the torsor difference
argument of `Cocycle.isTrivial_of_torsor_section`. Write $U$ for the cover,
$X$ for the left torsor and $u$ for its point over $U$. The cocycle satisfies
$\xi(a,c)u(c)=u(a)$. Given a point $p$ of $X$ over $S'$ and a compatible
cover $r\colon V\to U$ over the change of base $S'\to S$, let $f$ be the
unique element on $V$ with $fp=u(r)$, using the pullback of $p$ to $V$.
For two maps $a,c\colon Z\to V$ over $S'$, both pullbacks of $p$ agree.
The transition law therefore gives
$$\xi(ra,rc)f(c)p=f(a)p.$$
Uniqueness of the torsor difference gives
$\xi(ra,rc)=f(a)f(c)^{-1}$. The equivalence `baseChangePointsEquiv`
identifies this equality with the required coboundary formula for the
base-changed group.

## Finite completions and point topologies

`Cocycle.eventually_isTrivial_baseChangePullback` applies this calculation
to `CocycleTorsor.torsor` for a connected reductive group over a number
field and the cover given by a field extension. The torsor is smooth,
affine and surjective. Its translation map is an isomorphism, so
`AlmostAllPlacesTorsorPoints.eventually_nonempty_ringPoint_of_torsor`
supplies the required point over almost every finite completion. We take
the canonical pullback cover there.

The adjoint group of the presentation is quasi-split and hence connected
reductive. Applying the preceding result to its discrepancy gives the
triviality hypothesis for `QuasiSplitInnerForm.baseChangeIsoOfTrivial`.
Write $m$ for the induced homeomorphism on points of the two base-changed
groups, directed from the model to the original group. It preserves
multiplication by `affinePointsIsoHomeomorph_map_mul`. If $a$ and $q$ are
the respective point identifications of the original group and its model
with their base changes from `affinePointsBaseChangeContinuousMulEquiv`,
we take $i=q^{-1}\circ m^{-1}\circ a$. Cancelling both inverse pairs gives
$m(q(i(x)))=a(x)$ as required.
