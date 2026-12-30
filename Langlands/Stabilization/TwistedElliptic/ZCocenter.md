# An upper bound and a lifting criterion for localization orders

Let $G$ be connected reductive over a number field $F$.
`card_shaOne_le_dualCentreSha` proves

$$
\operatorname{Nat.card}(\operatorname{ShaOne}(G))\leq
\operatorname{Nat.card}(\operatorname{DualCentreSha}(G)).
$$

For any z-extension $H\to G$ and cocenter $q:H\to T$,
`shaOrder_iff_surjective_zCocenter` says that equality holds if and only
if every everywhere locally trivial $T$-torsor class lifts to an everywhere
locally trivial $H$-torsor class. For $G$ with simply connected derived
group one can use its own cocenter by `shaOrder_iff_surjective_cocenter`.

## Injectivity

The argument refines the cocenter method of `SimplyConnectedDerivedHasseFinite`.
An everywhere locally trivial cocycle has trivial image in the adjoint
quotient by `hasse_of_adjoint`. Lifting the trivializing cochain over
the algebraic closure gives a cohomologous central cocycle. This is
`exists_central_hasse_representative`.

Given two classes with the same image in a commutative group scheme,
represent the first by such a central cocycle. Its inner twist has identity
charts. Thus the difference from the second cocycle is a cocycle of the
original group, still locally trivial. In the commutative target the
projected difference is a coboundary. If the neutral fibre is trivial,
the difference is trivial and the two classes agree. This proves
`hasse_injective_of_neutral_fibre`. Applying `Elliptic.trivialFibre`
when the derived group is simply connected gives `hasse_injective_cocenter`.

## Orders

For a simply connected derived group, `cocenterDualCentreEquiv` identifies
the dual localization kernel of the cocenter torus with that of the group.
Torus duality gives the order of the torus Hasse kernel, so the injective
map just constructed is surjective exactly when the two orders agree.
For general $G$, `zCocenterEmbedding` first lifts through the bijection
`zExtensionHasseEquiv` and then applies the cocenter injection. The bound
follows by finiteness for tori and `card_dualCentreSha_zExtension`.
The equivalence `shaOrder_iff_zExtension` transports the equality criterion.
