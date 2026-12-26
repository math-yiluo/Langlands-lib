# Rational characters and the algebraic fundamental group

Let $a$ specify a maximal torus $T$ of $G$ and a simply connected cover of the
derived group. Write $T_{\mathrm{sc}}$ for its preimage torus and $K$ for an
algebraic closure of the ground field $F$. Use the presentation

$$
\pi_1(G,a)=X_*(T_K)/\operatorname{im} X_*(T_{\mathrm{sc},K})
$$

of `AlgebraicFundamentalGroup.Choice.atChoice`. The action on this quotient is
`Choice.galoisRepresentation`. The character module in the ambient dual centre
model of `Elliptic.GaloisTransfer.CentreModels` uses this presentation. The
comparison with the real split space in `RationalPairing` calls for the integral
dual of this module, with its Galois invariants and twist action. This is the
motivation from Labesse (2004), V.1, p. 521, and Mœglin–Waldspurger, vol. 2,
VI.6.2, p. 706. The following lattice construction is derived from the indicated
scheme and lattice results.

`FundamentalPairing.pair` sends a rational character $\chi$ to the functional

$$
[\nu] \longmapsto \langle (\chi|_T)_K,\nu\rangle .
$$

`onTorus_sc` uses the pullback square defining the preimage and the triviality of
a character on the derived group to show that this vanishes on the whole image
of $X_*(T_{\mathrm{sc},K})$. This gives the functional on the integral quotient
by `Submodule.liftQ`. `adjoint` proves the pullback identity on representatives
for any automorphism preserving the marked torus, by composing morphisms.

In characteristic zero the geometric torus splits. The perfect lattice pairing,
injectivity of scalar extension, and injectivity of restriction to a subgroup
containing the centre give `injective`. The Galois pairing formula gives
`invariant` directly on representatives.

Conversely, pull an invariant integral functional back to $X_*(T_K)$. Perfectness
produces a unique geometric character. Moving a Galois action across the pairing
shows that this character is fixed. `torus_descent` applies
`galoisInvariantLattices` to obtain a rational torus character. Each absolute
coroot belongs to the kernel of the projection by
`Choice.corootImage_eq_corootSpan`, so the character lies in
`MarkedCharacters.annihilator` by `mem_annihilator`. Thus `mem_range_iff`
identifies the range with the invariant functionals **assuming**
`MarkedCharacters.Extends` for this maximal torus. This last hypothesis is the
integral extension property for characters killing all the absolute coroots.
