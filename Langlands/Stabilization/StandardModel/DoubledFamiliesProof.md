# Proof of the doubled pair constructions

The theorem `doubledFamilies` proves
`DoubledFamiliesStatement.{u, i, w, r, t, l, k}` from the module
`Langlands.Stabilization.StandardModel.DoubledFamilies`. Write $C$ for the
component terms `X.terms hs ha` of the main datum $g$, $C^\vee$ for the
terms `X'.terms hs ha` of the companion datum $d$, $Q$ for the compatible
families projected at $g$, $Y_g$ and $Y_d$ for the two members of a family
$Y$, and $L$ for the augmented spectral side
`Q.spectralWith (extra Q Cv memberV levi)`. The piece of $L$ at `none` is
the added term
$\frac18\bigl(\operatorname{levi}(Y_d) - C^\vee.\mathrm{op}(1, Y_d)\bigr)$,
and the piece at `some e` is `Q.iota e * Q.trR e`.

## The critical identity

The weight rule `Weights.elliptic` of the main datum turns its barred
weight $1/8$ into `Weighted … C.ell (1 / 8)`. The full-set rule
`Weights.full` of the companion turns its barred weight $-1/8$ and the
hypothesis `ψ'.ellipticSet X'.barred = Set.univ` into
`Weighted … Finset.univ (-1 / 8)`. These two comparisons, $g \ne d$,
equality of residual forms away from $\{g, d\}$ (`Away`), genericity of
$C^\vee$, the subsingleton component group of $\psi'$ and the
identification of the endoscopic form of $C^\vee$ at $1$ with `levi` are
the inputs of `CriticalBalance.Identities.doubled`. Its conclusion is, for
every family $Y$,

$$
L.\mathrm{lhs}(Y) = \frac18 \sum_{x \in C.\mathrm{ell}} \varepsilon(x)
\bigl(C.\mathrm{endo}(s_\psi x, Y_g) - C.\mathrm{op}(x, Y_g)\bigr).
$$

The added term in `Identities.doubled` is `extra Q Cv memberV levi` by
definition, so the left side is the one of the spectral side on which
`FamilyPlace.Ready` is assumed. Both constructions below use this single
identity and this single `Ready`.

## The Arthur pair

The private lemma `arthur_double` fills `ArthurSummed.DoubledPair`.

* `Weights.unique` turns the hypothesis that `ψ.ellipticSet X.barred`
  has exactly one element into $C.\mathrm{ell} = \{x_1\}$.
* The component group of $C^\vee$ is a subsingleton, so `Finset.univ` is
  $\{1\}$. The companion component is $x_1^\vee = 1$, and the endoscopic
  form at it is `levi` by hypothesis.
* The index of the added piece is `none`. Its value is the required
  difference by the definition of `spectralWith`, so `companion_eq`
  holds by reflexivity.
* For `lhs_eq`, the critical identity is rewritten: the signed sum on the
  singleton $\{x_1\}$ is one term, and the second half of
  `Ready.generic` (the sign character of $C$ is trivial) removes the
  factor $\varepsilon(x_1)$. What remains is
  $\frac18\bigl(C.\mathrm{endo}(s_\psi x_1, Y_g) - C.\mathrm{op}(x_1, Y_g)\bigr)$,
  the right side of Arthur's (5.2.13), with the argument $s_\psi x_1$
  left as it is.
* Genericity of $C$, the embedding of $L$, factorization, expansion,
  triviality only at $1$, regularity on $C.\mathrm{ell}$ and
  supplementary vanishing are the fields of the given `Ready` for $L$
  and the place $H$.

The asserted equalities of the terms, the spectral side, the place, the
companion projection, the Levi form and the index `none` hold by
reflexivity.

## The Mok pair

The private lemma `mok_double` fills `MokSummed.DoubledPair`. Given the
half weights `Q.iota e = 1 / 2`, the labels `loc : Case1 1 1 ≃* ψ.Components`
and `locV : Case2 1 ≃* ψ'.Components`, and the description of
`ψ.ellipticSet X.barred` as the image of `ell1 1 1` under `loc`,
`Weights.labels` with $q = n = 1$ gives the same description of
$C.\mathrm{ell}$. The field `identity` is the critical identity, with its
right side not expanded; `descent` is the identification of the
endoscopic form at $1$ with `levi`; `genericV` is genericity of $C^\vee$;
the place properties and supplementary vanishing come from the same
`Ready`. Both isomorphisms are stored in the record, so the two
dependent-pair equalities and the remaining heterogeneous equalities hold
by reflexivity.
