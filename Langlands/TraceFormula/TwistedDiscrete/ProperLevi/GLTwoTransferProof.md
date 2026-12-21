# From induced transfer to the two exchanges of GL₂ over ℚ

`glTwoTransfer_of_inducedTransfer` deduces `GLTwoTransferStatement` from
`GLTwoBorelsStatement`, `GLTwoRegularityStatement` and
`InducedTransferStatement`. It specializes the transfer of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.1, to the ordinary and pinned exchanges with both characters
trivial. The same measured pair of Borels works for both.

## Rational and adelic actions

Write \(d\) for the principal image of the permutation matrix and let
\(\theta\) be the identity or the adelic pinned involution. The formula for
`AdelicGroupPoints.map_innerIso_hom` identifies the action of the ordinary
exchange with conjugation by \(d\). For the composite, evaluation at an
adelic point and associativity of the scheme maps put the pinned involution
first. Thus the action in each case is \(g\mapsto d\theta(g)d^{-1}\).
The two relevant clauses of `GLTwoRegularityStatement` give determinant
\(-2\) for the difference from the identity on the quotient by scalars.

## Transfer of continuous sections

For an arbitrary measured pair, the compatibility of the parabolics and the
maps of the parabolic, Levi and radical from `GLTwo.Exchange` give
`InducingParabolic.Transport`. Apply `InducedTransferStatement` with the
upper parabolic quotient subgroup and \(\xi=\omega=1\). The characters
are continuous and trivial on every subgroup, and the central character
identity reduces to \(1=1\cdot 1\). This gives both realized actions
and, for any such pair of actions, the family of unitary maps \(T_a\)
with the realization, translation and uniqueness properties.

To identify \(T_a\) on a section \(v\) representing \(h\), the source graph
equivalence gives a form with value \(h\) and evaluation \(v\). The
realization property carries it to a form with value \(T_a h\). Applying
`transfer_apply` and simplifying both characters gives the evaluation
\[
 g\longmapsto v\bigl(\theta^{-1}(d^{-1}ga)\bigr).
\]
The target graph equivalence makes this an actual section representing
\(T_a h\). Finally `isTwistedTransfer_of_realizes` applies to the two
isometric twisted representations. The twist by the trivial character
acts as the identity on vectors, yielding both
\(T_a h=\rho_Q(ad^{-1})T_d h\) and
\(\rho_Q(a\theta(g)a^{-1})T_a h=T_a(\rho_P(g)h)\) for the original actions.

## Final application

`glTwoTransfer` applies `glTwoTransfer_of_inducedTransfer` to three results.
`glTwoBorels` supplies a measured Borel pair. Specializing `glTwoRegularity`
to \(\mathbb Q\) gives the two determinant identities. For every measured
pair, `inducedTransfer` supplies the transfer on the completed discrete
induced spaces, once for the ordinary exchange and once for the pinned exchange.
