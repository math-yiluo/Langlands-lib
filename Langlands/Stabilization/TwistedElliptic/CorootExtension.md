# Integral extension from a maximal torus

Let \(G\) be a connected reductive group over a field \(F\) of
characteristic zero and let \(i:T\hookrightarrow G\) be a maximal torus.
`MarkedCharacters.restrictionEquiv` is the additive isomorphism
\[
  X_F^*(G)\ \xrightarrow{\ i^*\ }
  \{\chi\in X_F^*(T)\mid
    \langle\chi_{\overline F},\alpha^\vee\rangle=0
    \text{ for every absolute coroot }\alpha^\vee\}.
\]
The map is restriction by `restrictionEquiv_apply`. Its surjectivity
gives `extends_of_isMaximalTorus` in the form `MarkedCharacters.Extends`
used for the marked tori in the elliptic comparison.

## Proof

Choose the simply connected cover of the derived group and form the
preimage torus \(T_{\rm sc}\). By `Choice.corootImage_eq_corootSpan`,
the image of its geometric cocharacter lattice is the integral span of
the coroots. For a character in the displayed annihilator, its pullback
to \(T_{\rm sc}\) pairs to zero with every cocharacter. Perfection over
the algebraic closure and injectivity of base change imply that this
pullback is zero over \(F\) (`sc_zero_of_annihilator`).

`mem_range_of_sc_zero` works over any field given this last vanishing.
Descent along the central cover gives triviality on
\(G_{\rm der}\times_G T\). The restriction of the cocenter map
\(q:G\to G/G_{\rm der}\) to \(T\) is a surjective homomorphism of tori,
hence faithfully flat and quasi-compact. Its kernel is the same
intersection with the factors reversed. `FpqcHomDescent.hom` descends
the character itself to \(G/G_{\rm der}\), and composition with \(q\)
extends it to \(G\).

Conversely the restriction of every rational character annihilates the
coroots by `FundamentalPairing.mem_annihilator` applied to its functional
on the algebraic fundamental group. Restriction is injective by
`injective_of_center`, since the maximal torus contains the center.
Thus the equivalence follows from the coroot image, cocenter and descent
results without any finite-index ambiguity.
