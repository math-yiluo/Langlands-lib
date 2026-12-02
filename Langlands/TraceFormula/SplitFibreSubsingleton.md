# Summands of `L²([GL_n])` with given Hecke characters

Let `E` be a number field, `G = GL_n` over `E`, and `P j` a family of closed subspaces of the
canonical `L²([G])`. The module `Langlands.TraceFormula.SplitFibreSubsingleton` derives, from
the strong multiplicity one clause of `GeneralLinearCuspidalTestSpectralExpansionStatement`
(taken verbatim as the hypothesis `hsmo`) and from factorization data
`D j : SummandFactorization hG U hU μp μinf (P j)` for compact open subgroups `U p` with
underlying subgroups `GL_n(O_p)`, that a member of the family is determined by its Hecke
characters off a finite set of places.

## Results

* `eq_of_heckeCharacter_eq`: let `T₀` be a finite set of finite places and `j`, `k` indices
  such that at every `p ∉ T₀` the `U p`-fixed vectors of the local components `(D j).ρ p` and
  `(D k).ρ p` form a line, and the Hecke characters `(D j).heckeCharacter p` and
  `(D k).heckeCharacter p` are equal. Then `j = k`.
* `subsingleton_heckeFibre`: for characters `χ x` of the Hecke algebras at the places
  `x ∉ T₀` and any predicate `Q`, the type of the members `j` with lines of fixed vectors off
  `T₀`, with `(D j).heckeCharacter x = χ x` for all `x ∉ T₀` and with `Q j`, has at most one
  element. This is the shape of the split-side fibre in
  `exists_hasSum_heckeArchimedeanFibre`.

## Proof

For `eq_of_heckeCharacter_eq`, apply `hsmo` to `U`, `μp`, `j`, `k` and `T₀`. At a place
`p ∉ T₀` take the character `χ = (D j).heckeCharacter p`. Both `P j` and `P k` contain a
nonzero `U p`-fixed smooth vector of the local action
(`SummandFactorization.exists_fixed_smooth_vector`), and the Hecke algebra acts on the
`U p`-fixed smooth vectors lying in `P j`, respectively in `P k`, by `(D j).heckeCharacter p`,
respectively by `(D k).heckeCharacter p = χ` (`SummandFactorization.cornerAction_smooth`).
`subsingleton_heckeFibre` follows since two members of the fibre have the Hecke characters
`χ x`.
