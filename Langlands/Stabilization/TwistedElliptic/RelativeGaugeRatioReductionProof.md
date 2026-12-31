# The relative Tamagawa comparison via a z-extension

`relativeGaugeRatioReduction` proves `RelativeGaugeRatioReductionStatement`
in every universe. The proof is conditional on the four statements in
[the reduction](RelativeGaugeRatioReduction.md). It actually obtains
eventual equality of the ratio before taking its limit.

## The invariant

For a number field $F$, let $L$ be the filter `atTop` on finite sets of
places ordered by inclusion. For a gauge level $a$ of dimension $d$ and
a positive strip covolume $v$, `value` uses the rational vector space
$\mathbb R\times\operatorname{Germ}_L(\mathbb R)$ and the element

$$
 W(a,v)=\left(d,\left[s\longmapsto
 \log a.\mathrm{volume}(s)-\log v-
 \sum_{p\in s}\log \mathrm{gaugeBall}(p,d,1)\right]\right).
$$

`Represents A x` records a level $a$ on $A$, a measure with strip
covolume $v$, the connected order formula for $v$, and $x=W(a,v)$.
The measure used to specify $v$ is allowed to differ from the one
in the level. For a prescribed level and positive connected order,
`representsGiven` uses `connected_existsUnique_isCovolume`.

For auxiliary groups, `levelExists` embeds the group into a general
linear group using `IntegralLinearEmbedding.exists_isClosedSubgroup_of_pid`,
chooses a finite Lie basis and invokes `exists_gaugeLevel` at covolume
one. `representsExists` pairs this level with a measure and order from
`connectedTamagawa`. The function $w$ of `torusValues` fixes one such
value on each torus, extended by zero to the rest of its domain.

## Two integrations

By `valueAdd`, equality of dimensions and eventual equality of sums of
logarithmic factors give an equality in the vector space. The second
coordinate uses `Germ.coe_eq`. For a sequence with central torus kernel,
`centralAdd` obtains the required measure identity from
`CentralTamagawaIntegrationStatement` for the three representative measures,
then applies `GaugeQuotientStatement`. In particular $w$ is additive on
exact sequences of tori since every subgroup of a commutative group is
central.

For the sequence of a simply connected derived subgroup and a cocenter,
`derivedAdd` uses the same gauge quotient assertion. Here
`CocenterIntegrationStatement` supplies the measure identity with a
measure of strip covolume one on the derived subgroup. This leaves the
volume of its level explicit and requires no order computation on that
subgroup.

## Cancelling the common torus

`compareCover` chooses a z-extension $Z\to H\to A$, a simply connected
derived group $C$ of $H$ with level $c$, and an actual cocenter $T$ of
$H$. Let $x$ represent $A$ and $y$ represent $H$. For any torus $U$ with
the geometric characters of $A$ as a Galois module, the two integrations
and the [algebraic comparison](RelativeGaugeCharacters.md) give

$$
 w(Z)+x=y=W(c,1)+w(T)=W(c,1)+w(Z)+w(U).
$$

The last equality uses `TorusAdditiveInvariantStatement` through
`torusDifference`. Cancelling $w(Z)$ gives $x=W(c,1)+w(U)$, and
`coversDerived` verifies the required cover property of $C$.

Given $a,b$ of dimension $d$ with positive orders $v,w_0$, take $U$ to
be a cocenter of the first group. The character hypothesis makes it
suitable for the second as well. Applying `compareCover` twice with the
same function on tori and rearranging gives

$$ W(a,v)+W(f,1)=W(b,w_0)+W(c,1), $$

where $c,f$ are levels on covers of the respective derived groups.
`coverDimensions` cancels $d$ in the first coordinate. With the cover
dimensions now equal, `ratioEventually` takes representatives of the
second coordinate and cancels the matching sums of logarithms of additive
unit ball volumes. The four volumes are positive by `GaugeLevel.volume_pos`.
Injectivity of the real logarithm on the positive reals therefore gives

$$
 \frac{a.\mathrm{volume}(s)/b.\mathrm{volume}(s)}
 {c.\mathrm{volume}(s)/f.\mathrm{volume}(s)}=\frac{v}{w_0}
$$

for all $s$ containing some fixed finite set of places. The constant
limit gives the conclusion.
