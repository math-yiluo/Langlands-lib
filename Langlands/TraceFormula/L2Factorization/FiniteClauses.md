# The local factors of an irreducible summand of `L²([G])` at the finite places

Module `Langlands.TraceFormula.L2Factorization.FiniteClauses`.

Let `P` be an irreducible subrepresentation of the canonical `L²([G])`
(`Analysis.IsIrreducibleSubrepresentation`).

* `summand_invariant`, `summand_restrict_irreducible`, `summand_restrict_inner`,
  `summand_restrict_continuous_place`: the restriction of `Rb` to `P` is an irreducible unitary
  representation of `G(𝔸_F)` on `P` (Library `IsotypicTrace.restrictAction_irreducible`) with
  continuous orbits under each `G(F_p)`.
* `exists_finite_factor`: given `Langlands.FinitePlaceFactorOccurrenceStatement`, for every finite
  place `p` there are an irreducible admissible representation `ρ` of `G(F_p)` and a nonzero
  equivariant linear map `j : V → P`. The statement is applied with `A = G(𝔸_F)`, the restricted
  action on `P` and `incl = ofPlace`, using the splitting `IsotypicTrace.exists_split` of
  `G(𝔸_F)` at `p`.
* `finite_factor_isotypic`: every smooth irreducible representation `ρ'` of `G(F_p)` with a
  nonzero equivariant linear map into `L²([G])` with range in `P` is isomorphic to `ρ` (Library
  `IsotypicTrace.isotypic_of_occurrence`).
