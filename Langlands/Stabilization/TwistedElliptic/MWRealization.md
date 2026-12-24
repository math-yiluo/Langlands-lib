# Realization over a quasi-split group with inner twist

`MWRealizationStatement` combines the map of Mœglin–Waldspurger,
vol. 2, VII.1.2, pp. 751–756, with the bijectivity assertion of
VII.1.3(i), pp. 756–757. The statement requires the inputs defining the
map to exist. For all frames it asserts injectivity on the rational
semisimple stable classes and compatibility with the parameter of every
admissible pair over a special prenorm. When the group is quasi-split and
the automorphism at the origin becomes inner over the algebraic closure,
it asserts bijectivity and realization of each positive representative.
Changing the rational origin composes the twisting automorphism with
an inner automorphism. The character in the endoscopic problem does
not enter this parameter map.

`MW.Realizes` keeps the transporter $x$ in the quasi-split chart. For
the rational point $r$, the coordinate
$q=x\phi(r)\theta^*(x)^{-1}$ represents $\mu$, and the translated
cochain
$$
 n_\sigma=xu_\sigma\sigma(x)^{-1}
$$
acts by the prescribed Weyl cocycle. It carries $\sigma(q)$ to
$z_\sigma q$ and preserves the Borel of the connected centralizer
after Galois transport. These conditions record the representative
used in VII.1.3(ii). The statement makes no separate claim about
constructing a quasi-split group scheme for the centralizer.

## Reduction to Weyl lifting

`MW.of_lifting` is conditional on the association and prenorm inputs
of `MWAssociation`, the frame and parameter theorem of `MWParameters`,
and `MW.Lifting` in the quasi-split inner case. The latter requires
that the pinned twist fix the torus pointwise, that the torus lie in
the chosen Borel, that transport to this torus imply quasi-semisimplicity,
and that one $x$ lift the entire Weyl cocycle by the formula above.

The lifting step in MW, p. 757, cites [44]. In Kottwitz, *Rational
conjugacy classes in reductive groups* (1982), the rational point on the
twisted quotient is Lemma 2.1, p. 787. `MW.FixedCosets` writes that
condition with the left Weyl action. For lifts $m_\sigma$ of the Weyl
elements it asks for
$$
 \sigma(g)m_\sigma^{-1}T=gT.
$$
`lift_of_fixedCosets` proves the reduction when there is a $y$ for which
$c_\sigma=yu_\sigma\sigma(y)^{-1}$ is central. Taking $x=g^{-1}y$
gives $n_\sigma=c_\sigma g^{-1}\sigma(g)$. The last factor
$g^{-1}\sigma(g)$ acts like $m_\sigma$ on the torus by the fixed
coset equation. The central factor belongs to the torus and acts
trivially. This calculation retains the inner form's original cochain.
The fixed coset theorem and the existence of $y$ are hypotheses of
this reduction.

## From a lift to the stable class

`Lifting.based` compares the lift with the one supplied by positivity
at $q$. Their ratio lies in the torus by faithfulness. It preserves
the Borel by membership and fixes $z_\sigma q$ by twisted conjugation,
since the twist fixes the torus. Thus the lifted elements satisfy both
conditions in `Frame.Based`.

`Lifting.realizes` lifts the coinvariant to $q$ and inverts the geometric
chart after undoing conjugation by $x$. The first condition in
`Frame.Based` gives precisely the translated descent equation, so
`twistedInnerForm_forall` gives rationality by Labesse (2004), III.2.2,
pp. 498–499. The torus condition supplies quasi-semisimplicity.

Finally, if a prenorm of this point has transporter $y$,
`Realizes.associated` uses $xy^{-1}$ to take it to $q$. Its transported
cochain is exactly $n_\sigma$, so the connected correction is the
identity. `Realizes.chi_eq` now follows from `chi_prenorm` and
`parameter_of_associated`. Induction on the parameter quotient gives
surjectivity, and `MW.injective` gives the other half of bijectivity.
