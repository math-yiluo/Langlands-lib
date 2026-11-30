# Hecke operators acting by a scalar on fixed vectors

Module `Langlands.TraceFormula.L2Factorization.HeckeScalar`.

## Fixed vectors of an irreducible unitary representation split by a local group

Setting of `Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction`: an irreducible unitary
representation `π` of a group `A` on `E`, a locally profinite `Gv` with `ι : Gv →* A` splitting
`A` as in `IsotypicTrace.exists_split`, continuous orbits under `Gv`, and a nonzero equivariant
`j₀ : V → E` from an irreducible admissible `ρ`.

* `integral_eq_smul_of_fixed`: if a Schwartz–Bruhat function `f` acts on the `K`-fixed vectors of
  `ρ` (by `Hecke.integratedAction`) as a scalar `c`, then `∫ f(y) π(ι y) x dμ = c • x` for every
  `K`-fixed `x ∈ E`. The Library's `IsotypicTrace.exists_occurrence_decomposition` writes `E` as
  the closed span of closures of occurrences of `ρ`; the projection of `x` onto each of them is a
  `K`-fixed vector `j(v)` with `v` `K`-fixed (`exists_fixed_preimage_of_mem_closure`), on which the
  integral acts by `c` (`map_integratedAction`); so the difference of both sides is orthogonal to
  every occurrence, hence zero.
* `fixedVectors_ne_bot_of_fixed`: a nonzero `K`-fixed vector of `E` forces `ρ` to have nonzero
  `K`-fixed vectors (the same decomposition: some projection of the vector is nonzero).

## Unimodularity of the local groups

* `placeHaar_isMulRightInvariant`: every Haar measure on `G(F_v)`, for `G` connected reductive,
  is right invariant. The modular character of `G(F_v)` is the absolute value of the adjoint
  determinant (`PlaceGroupPoints.localModularCharacterAdjointDeterminant`), which is trivial for
  connected reductive groups
  (`Lie.connectedReductiveAdjointDeterminant_of_centralDerivedProduct` with
  `reductiveCentralDerivedProduct`).
* Such a right invariant Haar measure is inversion invariant by the Library's
  `Langlands.Global.ConstantTermAverage.isInvInvariant_of_isMulRightInvariant`; this is used in
  `HeckeClauses`.

## Characters of the Hecke corner on a line

* `apply_eq_trace_smul`: on a one-dimensional space, every endomorphism is multiplication by its
  trace.
* `cornerCharacter`: for a smooth `ρ` whose `K`-fixed vectors form a line, the `ℂ`-algebra
  homomorphism `Hecke.HeckeAlgebra.Corner ν K hK →ₐ[ℂ] ℂ` sending `h` to the trace of
  `Hecke.cornerAction ν ρ hρ K hK h` on the line (multiplicative by `apply_eq_trace_smul`).
* `cornerAction_eq_cornerCharacter_smul`: the corner acts on the line by this character.
