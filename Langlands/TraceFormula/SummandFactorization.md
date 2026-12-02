# The factorization data of an irreducible summand of `L²([G])`

Let `G` be a connected reductive group over a number field `F`, `U p` compact open subgroups of
the groups `G(F_p)` at the finite places, `μp p` Haar measures on the `G(F_p)` and `μinf` a Haar
measure on `G(F_∞)`. The statement
`GroupSchemeL2ExactRestrictedTraceFactorizationStatement` attaches to every irreducible closed
invariant subspace `P` of the canonical `L²([G])` local components, an archimedean component, a
finite exceptional set of places and a constant. This module bundles that output and derives
its first consequences. It introduces no new mathematics beyond the statement; the consequences
are elementary.

## The structure

`SummandFactorization hG U hU μp μinf P` has the following fields.

* `V p`, `ρ p`, `admissible`, `irreducible`: the local component at `p`, an irreducible
  admissible representation of `G(F_p)`.
* `embedding`, `unique`: a nonzero intertwining map from `ρ p` into `P` for the local action
  `summandLocalAction hG p` (the right regular representation restricted to `G(F_p)`), and the
  uniqueness of `ρ p` among smooth irreducible representations with such a map.
* `H`, `σ`, `norm_σ`, `measurable_σ`, `continuous_σ`, `irreducible_σ`, `embedding_σ`, `unique_σ`:
  the archimedean component, an irreducible unitary representation of `G(F_∞)` with an isometric
  intertwining embedding into `P`, unique up to unitary equivalence.
* `Ebad`, `spherical`, `hecke`: off the finite set `Ebad`, the `U p`-fixed vectors of `ρ p`
  form a line and `P` contains a nonzero `U p`-fixed smooth vector; whenever the fixed vectors
  form a line, the Hecke algebra of `U p` acts on the fixed smooth vectors in `P` and on the
  fixed vectors of `ρ p` by one character, bounded by the `L¹` norm and compatible with the
  involutions.
* `c`, `c_pos`, `measure_eq_one`, `box`, `trace_formula`: the constant `c > 0`; `μp p (U p) = 1`
  off `Ebad`; the volume of the box `{y | y_∞ ∈ W, y_p ∈ U p for all p}` for `Measure.haar`
  equals `c · μinf W · ∏_{p ∈ Ebad} μp p (U p)`; and for `S ⊇ Ebad`,
  `tr (P R(f) P) = c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)` for restricted tensor products `f`.

`nonempty_summandFactorization` obtains the structure from the statement.

## Consequences

* `SummandFactorization.c_eq`: the constant does not depend on the summand. For two summands
  the products of the volumes `μp p (U p)` over the two exceptional sets both equal the product
  over the union, since the volumes are `1` off either set. The box formula for a compact set
  `W` with nonempty interior then gives `ofReal c · μinf W · B = ofReal c' · μinf W · B` with
  `0 < μinf W < ∞` and `0 < B < ∞`.
* `SummandFactorization.exists_injective_embedding`: the embedding of `ρ p` into `P` is
  injective, because `ρ p` is irreducible.
* `SummandFactorization.exists_fixed_smooth_vector`: if the `U p`-fixed vectors of `ρ p` form a
  line, the image of a nonzero fixed vector under the embedding is a nonzero `U p`-fixed smooth
  vector of the local action lying in `P`.
* `SummandFactorization.heckeCharacter` and the lemmas `cornerAction_smooth`,
  `norm_heckeCharacter_le`, `heckeCharacter_star`, `cornerAction_local`: the character of the
  Hecke algebra of `U p` on a line of fixed vectors, with its four properties.
* `SummandFactorization.operatorTrace_compression_heckeTests`: let `T₀ ⊆ S` be finite sets of
  finite places such that, for `p ∉ T₀`, `μp p (U p) = 1` and the `U p`-fixed vectors of `ρ p`
  have dimension `0` or `1`. For a restricted tensor product `f` whose factors at `p ∈ S \ T₀`
  are Hecke elements `h p`, the trace of the compression of `R(f)` to `P` is
  `c · tr σ(f_∞) · ∏_{p ∈ T₀} Θ_{ρ p}(f_p) · ∏_{p ∈ S \ T₀} χ_p(h_p)` if the fixed vectors form
  a line at every `p ∉ T₀`, and zero otherwise. This combines the two cases of the module
  `SummandTraceAtHeckeTests`; a place `p ∉ T₀` without fixed vectors lies in `Ebad` by the field
  `spherical`.
