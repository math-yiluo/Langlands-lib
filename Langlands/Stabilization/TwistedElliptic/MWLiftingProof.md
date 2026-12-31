# Lifting and realization in the quasi-split inner case

`mwLifting` proves `MWLiftingStatement`. Let $A$ be a frame of the
quasi-split chart $L$, let $G$ be quasi-split and let $D$ relate
$(G,\theta)$ to $L$, with $\theta$ geometrically inner.

## The pinned twist and the preserved pair

Write $E$ for the geometric group isomorphism of $D$, $r$ for the image
of the origin and $\psi$ for the twisting automorphism of $L$. If
$\theta=\operatorname{Int}(g)$ geometrically, compatibility gives
$$
\operatorname{Int}(E(g))=\operatorname{Int}(r)\psi.
$$
Thus $\psi$ is inner, by $r^{-1}E(g)$. The chart supplies a pinning
preserved by $\psi$. Applying `PinnedTwist.inner_trivial` to the pinned
torus and the simple-root vectors gives `MW.twist_eq_id`. In particular
$\psi$ fixes the frame torus pointwise. `MW.Frame.torus_le_borel` places
that torus in the Borel of the frame.

If the translate $q$ of a rational point $p$ by $w$ belongs to this
torus, `EndoscopicTorus.exists_preserved_pair` gives a Borel and maximal
torus preserved by the action at $q$. The isomorphism
$\operatorname{Int}(w)E$ intertwines the action at $p$ with this action
by `RationalQuasiSemisimple.intertwine`. Composing the two inclusions
with its inverse gives a preserved pair at $p$, proving the required
quasi-semisimplicity.

## The translated cochain

`MW.exists_rational_translation` in `MWInnerPinning` gives a point $y$
for which the group isomorphism descends to the base field and
$y u_\sigma\sigma(y)^{-1}$ is central. Given a Weyl cocycle, choose
representatives $m_\sigma$. By `MW.fixedCosets` in `MWFixedCosets`
there is a single point $b$ with $b^{-1}\sigma(b)m_\sigma^{-1}$ in
the frame torus. `MW.lift_of_fixedCosets` takes $x=b^{-1}y$.
The translated cochain at $x$ is the product of the central cochain
at $y$ and $b^{-1}\sigma(b)$. Hence it acts as prescribed on the torus.
This completes the four conditions of `MW.Lifting`.

## Consequences

`mwRationalRealization` applies `MW.Lifting.realizes` to give a rational
quasi-semisimple point and the transporter conditions of `MW.Realizes`
for every positive representative. This conclusion is independent of
any special prenorm assertion.

`mwRealization_iff_specialPrenorm` isolates the additional input required
by `MWRealizationStatement`. Its existential witness `MW.Inputs` contains
`SpecialPrenormStatement`, which quantifies over all characteristic-zero
fields in the given universe. Conversely, given that assertion,
`mwAssociation` and `prenorm` complete the inputs, and `MW.of_lifting`
uses `mwParameters` and `mwLifting` to obtain the full statement.

In universe zero `not_mwRealization` applies the forward implication and
then the negation of `SpecialPrenormStatement.{0}` proved in
[`specialPrenormCounterexample`](SpecialPrenormCounterexampleProof.md).
The counterexample over the reals has an ordinary prenorm and no special
prenorm. It applies because the witness `MW.Inputs` is required before the
quantifier over number fields. The realization theorem
`mwRationalRealization` above is independent of this witness.
