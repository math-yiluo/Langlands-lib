# The archimedean factor of an irreducible summand of `L²([G])`

Module `Langlands.TraceFormula.L2Factorization.InfiniteClauses`.

* `summand_restrict_continuous_infinite`: the orbits of `G(F_∞)` on `P` are continuous.
* `exists_infinite_factor`: given `Langlands.InfiniteFactorOccurrenceStatement`, there is a closed
  nonzero subspace `Winf ≤ P`, invariant under `αinf`, without closed `αinf`-invariant subspaces
  other than `⊥` and `Winf`. The statement is applied to the restricted action of `G(𝔸_F)` on
  `P` with `incl = ofInfinite`; the splitting hypothesis (every adelic point is
  `ofInfinite y · c` with `c` commuting with the image of `G(F_∞)`) is the Library's
  `RestrictedTensor.exists_ofInfinite_split`. The closed irreducible subspace of `P` it gives is
  mapped to `L²([G])`.
* `infinite_factor_isotypic`: every topologically irreducible unitary representation `σ'` of
  `G(F_∞)` with a nonzero bounded intertwiner `J` into `L²([G])` with values in `P` is unitarily
  equivalent to the action `σ` on `Winf`. Let `π` be the restricted action of `G(𝔸_F)` on `P`.
  The action `σ` is topologically irreducible, and the inclusion of `Winf` into `P` is a nonzero
  bounded intertwiner from `σ` to `π ∘ ofInfinite`. Since `P` is irreducible under `π`, the
  Library's `RestrictedTensor.span_boundedIntertwiners_eq_top` (with
  `RestrictedTensor.exists_ofInfinite_split`) shows that the ranges of these intertwiners span a
  dense subspace of `P`. The Library's `RestrictedTensor.unitary_isotypy`, applied to `J` viewed
  as an intertwiner into `P`, gives the unitary equivalence.
