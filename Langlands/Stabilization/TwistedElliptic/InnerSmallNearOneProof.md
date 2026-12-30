# Small torus representatives for inner abelianization

The chart carries the projection to \(G\) to the product
\(\pi(X)t\). The chart descent law makes this projection invariant
for the action on pairs. The geometric product map is smooth and
surjective with geometrically connected fibers, so `lift_near_one`
provides equivariant pairs with small torus coordinate. Equivariance
gives the covering equation in `HasInnerAb` with trivial cochain.

## Descent of the product

Write \(H\) for the quasi-split group, \(C\) for the simply connected
cover of its derived subgroup, and \(\psi:G_{\bar F}\simeq H_{\bar F}\)
for the group isomorphism of the chart. On the space of pairs over
\(\bar F\) put
\[
 P(X,s)=\pi(X)R.t(s),\qquad f(X,s)=\psi^{-1}(P(X,s)).
\]
`original` is \(f\) over \(\bar F\), and `projection` follows it by
the projection to \(G\) over \(F\). It takes the unit pair to \(1\).
`chart_galois` evaluates `galConj_groupIso` on \(f\) at the universal
pair. After moving the coefficients by \(\sigma\) and applying the
chart, the resulting \(H\)-coordinate is \(u_\sigma^{-1}P u_\sigma\).
This agrees with `twist_product` for a lift \(U\) of \(u\) modulo
the center. The coefficient projections also agree, so cancellation
of \(\psi\) identifies \(f\) after the twist with \(f\) followed by
the Galois map on \(G_{\bar F}\). Projecting to \(G\) gives
`twist_projection`.

## Lifting near the identity

`original_properties` identifies the geometric product as the base
change of the subgroup product \(C\times_F T\to H\). This product
is smooth by `derivedCoverTorusProductSmooth`. Surjectivity follows
from the derived subgroup times maximal torus decomposition and
surjectivity of the covering isogeny. The inverse image of the
maximal torus in \(C\) is a torus, so its geometric connectedness
gives geometric connectedness of the product fibers by
`geometricallyConnected_subgroupProductMap`. Base change and
composition with the chart isomorphism preserve these properties.

`smallNearOne` uses `innerLaws` and `exists_isInnerLift` to choose
\(U\). The action on pairs has an equivariant unit section and
invariant projections to \(G\) and \(T\). With the geometric
properties above, `lift_near_one` gives a neighborhood of \(1\)
in \(G(\mathbb A_F)\) where each point \(g'\) lifts to an equivariant
geometric adelic pair \((X,t)\) with \(t\) the extension of a point
\(s\in W\), for the prescribed neighborhood \(W\) of \(1\) in
\(T(\mathbb A_F)\).

## The abelianization witness

`product_adelic` compares the projection with the chart on geometric
adelic points. Thus the linear part of \(g'\) is \(\pi(X)R.t(t)\).
For \(a\) the diagonal image of \(U_\sigma\) and \(h=R.t(t)\),
equivariance gives
\[
 \sigma X=a^{-1}X\tau_h(a),\qquad X\tau_h(a)=a\,\sigma X.
\]
By `conj_wide` this second equality supplies the covering equation
with trivial cochain. The torus coordinate is Galois fixed, so
\((1,1,t)\) is the ambient cycle representing `R.ambientEdge s`.
These are the witnesses assembled in `innerAb_of_pair`. Pulling the
neighborhood back by the continuous translation \(g\mapsto g_0^{-1}g\)
gives the assertion at every \(g_0\). The proof of
`innerSmallNearOne` uses no special-point hypothesis.
