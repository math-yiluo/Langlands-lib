# Proof for a critical place of a compatible family

The theorem `familyPlace` proves `FamilyPlaceStatement`.

It first applies `CriticalPlaceStatement` to the component forms `X`, the
critical place `V` and the determinant presentation `d`. This gives a
relative labeling `ε` satisfying `V.packet.Expansions ε`, and four properties
of the place expansion `P := V.expansion hs ha ε`: factorization, the two basis
expansions, the trivial-class criterion `TrivialOnlyAtOne`, and regularity on the
elliptic set `(X.terms hs ha).ell`. The fourth conjunct of
`ComponentForms.Identities` turns genericity of the parameter `ψ` into
genericity of the component terms.

Next it applies `SupplementaryTracesStatement` to the same spectral side `B`,
the same expansion `P` and the character presentation `E`. The place
identification is `CriticalPlace.atMember hs ha A e V ε`. Its test, local and
complementary coordinates are identities, and its basis is `V.packet.basis`.
So the hypothesis on the members of `B`, the interpolation hypothesis on
`V.packet.basis`, and the leading-orbit hypothesis `E.Isolates P` for the
labeling `ε` are exactly the hypotheses of the supplementary trace result.
Its first two conclusions, `B.Embeds` and `B.SupplementaryVanishing P`, fill
the remaining fields of `FamilyPlace.Ready`.

For the last assertion, suppose that on every family `Y` the total `B.lhs Y` is
`c` times the elliptic signed sum at `B.member Y`. The third conclusion of the
supplementary trace result is applied with the finite set `P.support s` and the
coefficient function `P.coeff c s`, where `s` is the elliptic set. It has two
hypotheses:

- on trivial classes the coefficients vanish. This is
  `PlaceExpansion.coeff_eq_zero_of_trivialR`, which uses `TrivialOnlyAtOne`
  and regularity on `s`;
- on a product test `B.member Y = P.prod f g`, substituting the assumed
  identity and then the product turns `B.lhs Y` into
  `c * signedSum s (P.prod f g)`. This equals
  `∑ τ ∈ P.support s, P.coeff c s τ g * P.Θ τ f` by
  `PlaceExpansion.signedSum_prod_eq`, which uses factorization, the
  expansions and genericity of the terms.

The conclusion is that `E.c l = 0` for every index `l`. The proof never divides
by `c`.
