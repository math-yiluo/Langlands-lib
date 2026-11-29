# Restricted tensor product trace factorization on an irreducible cuspidal summand (proof)

Module `Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationProof` proves

- `Langlands.TraceFormula.groupSchemeCuspidalRestrictedTraceFactorization :
  GroupSchemeCuspidalRestrictedTraceFactorizationStatement.{u}`, with the universe `u` left free.

The statement is in the module of the same name
([statement page](GroupSchemeCuspidalRestrictedTraceFactorizationStatement.md)). Let `P` be a
nonzero closed irreducible invariant subspace of the cuspidal space `S`, and let `U v` be an
integral family of compact open subgroups. The statement gives local factors `ρ p` at all finite
places and an archimedean factor `σ`, all realized in `P` and making `P` isotypic. It gives a
finite set `Ebad` such that for every finite place `p ∉ Ebad` the subgroup `U p` has Haar
volume `μp p (U p) = 1` and the `U p`-fixed subspace of `ρ p` is one-dimensional. For test
functions with unit tails `1_{U v}` outside a finite set `places ⊇ Ebad`, the trace on `P` is a
constant `c > 0` times the archimedean trace times the local characters, and the twisted trace
has the analogous factorization.

The proof does not construct a restricted tensor product. The archimedean factor is the image of
an explicit idempotent built from rank-one local operators at the places of `Ebad`, and the
traces are computed by peeling off one finite place at a time. The work is done by the generic
modules `Langlands.TraceFormula.RestrictedTensor.*`, for an arbitrary irreducible isometric
action of `G(𝔸_F)` on a Hilbert space. This module applies them to the right action on `P`.

## Contents of the module

Auxiliary results (namespace `Langlands.TraceFormula.RestrictedTensor`):

- `surjective_of_twist`: let `π` be a topologically irreducible action of a group `A` on a Hilbert
  space and `J` a norm-preserving operator with `J ∘ π(a) = π(Θ a) ∘ J` for an automorphism `Θ`
  of `A`. Then `J` is surjective. The range of an isometry is closed (antilipschitz maps on
  complete spaces), it is invariant because `π(a) (J z) = J (π(Θ⁻¹ a) z)`, and it is `⊥` only
  if the space is zero.
- `exists_smul_of_fixedLine`: if the `K`-fixed space of `ρ` has dimension one and contains
  `w ≠ 0`, every `K`-fixed vector is a multiple of `w`.
- `twist_mem_fixedVectors`: a linear map `A` with `A ∘ ρ(g) = ρ(θ g) ∘ A`, for a topological
  automorphism `θ` preserving `K`, maps `K`-fixed vectors to `K`-fixed vectors.
- For a compactly supported continuous `f` on `G(𝔸_F)`, `groupSchemeFullAEL2CuspidalCompactness` gives compactness of its integrated operator on the cuspidal space.
- `exists_summand_factorization`: the conclusion of the target, clauses 4–10, for a generic
  setting. `πc` is an action of `G(𝔸_F)` on a Hilbert space `E` that preserves inner products
  and has continuous orbit maps, and its integrated operators of compactly supported continuous
  functions are compact. `P` is a nonzero closed invariant irreducible subspace of `E`. At every
  finite place, an irreducible admissible `ρ p` occurs in `P`. The hypotheses on `U`, `μp`,
  `μinf` and `ν` are those of the target. In the twisted clause, `Θ` is an automorphism of
  `G(𝔸_F)` acting as `θ v` on the components and embedded points at each finite place `v` and
  as `θinf` at infinity, and `θ v` preserves `U v` for all but finitely many `v`.
  `IP : P →L[ℂ] P` is norm-preserving with `IP ∘ π(a) = π(Θ a) ∘ IP`, where `π` is the
  restricted action of `πc` on `P`, and `Av p` are bijective `θ p`-twisted endomorphisms of
  the `ρ p`. The twisted trace is that of `RPf ∘ IP`, where `RPf` is the compression of the
  integrated operator to `P`.

## Proof of `exists_summand_factorization`

Let `π = IsotypicTrace.restrictAction πc P` be the action on `P`. It is norm- and
inner-product-preserving, has continuous orbit maps, and is topologically irreducible
(`restrictAction_inner`, `restrictAction_irreducible`). Its integrated operators are the
compressions of those of `πc` (`compression_integratedIsometricAction`), hence compact for
compactly supported continuous functions.

1. **Separation of operators.** At each finite place `p`, the occurrence of `ρ p` in `P` gives a
   nonzero occurrence `V p → P`. By `RestrictedTensor.occurrencesSeparate`, two bounded
   operators on `P` that agree on the ranges of all occurrences of `ρ p` are equal
   (`OccurrencesSeparate`). This uses irreducibility, preservation of inner products and the
   splitting `IsotypicTrace.exists_split` of adelic points at `p`.
2. **The finite set `Ebad`.** `finite_finrank_fixedVectors_ne_one` (module `AlmostUnramified`)
   shows that `Module.finrank (fixedVectors (ρ p) (U p)) ≠ 1` holds only at finitely many places.
   By hypothesis `μp p (U p) ≠ 1` holds only at finitely many places. By
   `exists_tailProjection_ne_zero` some tail projection `E_{S0}` is nonzero. `Ebad` is the union
   of these three finite sets. Then `E_{Ebad} ≠ 0`, since `E_{S0} = E_{Ebad} ∘ E_{S0}`
   (`tailProjection_comp_of_subset`). This gives clause 8.
3. **The archimedean factor.** `exists_rankOneData` gives rank-one local operators `ψ p ⊗ w p`
   with `ψ p (w p) = 1`, equal to the Hecke operator of the normalized indicator of `U p` for
   `p ∉ Ebad`. `H` is the image `M₀` of the unit projection
   `Q = (∏_{p ∈ Ebad} Y_p(ψ p ⊗ w p)) ∘ E_{Ebad}` (`unitSpace`), and `σ` is the restriction to
   `M₀` of the archimedean action (`unitAction`). Clause 4 is
   `unitAction_isContinuousRepresentation`. Clause 5 is `unitAction_isTopologicallyIrreducible`.
   Clause 6 takes for `jinf` the inclusion `M₀ → P → E`. Clause 7 is `unitAction_isotypy`,
   applied to the corestriction to `P` of the given `j`.
4. **Trace factorization.** `exists_unitTrace_factorization` (module `Trace`) gives `κ > 0`
   with the following property. Let `places ⊇ Ebad` be a finite set, `finf` a
   `μinf`-integrable function on `G(F_∞)` such that `σ(finf)` is trace class, and `fs p`
   Schwartz–Bruhat functions on `G(F_p)` such that
   `f(g) = finf(g_∞) · ∏_{p ∈ places} fs p (g_p) · 1[g_v ∈ U v for v ∉ places]` is
   `ν`-integrable. Then `π(f)` is trace class and
   `tr π(f) = κ · tr σ(finf) · ∏_{p ∈ places} Character.distribution (μp p) (ρ p) (fs p)`.
   Its proof peels off the finite places of `places` with the finite-list trace lemma
   `localProd_trace` (module `LocalTrace`). The test function of the target is indexed by the
   subtype of `places`. It is rewritten as a function `fs'` on all finite places, extended by
   `0`, and `π(f)` is identified with the compression `RPf`
   (`compression_integratedIsometricAction`). This gives clause 9 with `c = κ`. The helper
   itself proves that `RPf` is trace class, so the proof does not use the premise of clause 9
   that `RPf` is trace class; it uses only the trace identity.
5. **Twisted trace factorization.** By `surjective_of_twist`, `IP` is a surjective isometry,
   hence a linear isometric equivalence with inverse `Iinv`. Let `Ebad'` be `Ebad` together with
   the finitely many places where `θ p` does not preserve `U p`. For `p ∉ Ebad'`, `Av p`
   preserves the fixed line `ℂ w p` (`twist_mem_fixedVectors`, `exists_smul_of_fixedLine`), so
   `Av p (w p) = λ_p · w p` with `λ_p ≠ 0` because `Av p` is injective. Put `λ_p = 1` for
   `p ∈ Ebad'`, and let `A p = λ_p⁻¹ · Av p`. It is bijective, `θ p`-twisted, and fixes `w p`,
   hence every `U p`-fixed vector, for `p ∉ Ebad'`. `Ainf` is `unitTwistAction`, the restriction
   to `M₀` of `(∏_{p ∈ Ebad'} Y_p((ψ p ∘ A p⁻¹) ⊗ w p)) ∘ E_{Ebad'} ∘ IP`. It is bijective
   (`unitTwistAction_bijective`, using `Iinv`) and `θinf`-twisted
   (`unitTwistAction_intertwine`). `exists_unitTwistedTrace_factorization` (module `Twisted`)
   gives `κ > 0` with the following property. For a finite set `places ⊇ Ebad'` and `finf`,
   `fs p` and `f` under the same test hypotheses as in step 4 (`finf` is `μinf`-integrable,
   `σ(finf)` is trace class, the `fs p` are Schwartz–Bruhat, and `f` is `ν`-integrable), the
   operator `π(f) ∘ IP` is trace class and
   `tr (π(f) ∘ IP) = κ · tr (σ(finf) ∘ Ainf) · ∏_{p ∈ places} twistedDistribution (μp p) (ρ p) (A p) (fs p)`.
   The same rewriting as in step 4 gives clause 10 with `c' = κ`, where `π(f) ∘ IP` is
   identified with the target's `BP`. Again the premise that `BP` is trace class is not used.

## Proof of `groupSchemeCuspidalRestrictedTraceFactorization`

The proof introduces the binders of the target statement, including the `let`-bound `S` and
`πc`, the summand `P` and its hypotheses.

- The right action `πc` preserves inner products
  (`fullAEL2CuspidalRightTranslate … a`, `inner_map_map`) and norms
  (`norm_fullAEL2CuspidalBoundedRightAction`), and has continuous orbit maps
  (`fullAEL2CuspidalOrbitMap`).
- At every finite place `p`, `groupSchemeCuspidalIsotypicTraceFactorization` (module
  `Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof`) gives `V p`,
  `ρ p`, admissibility, irreducibility, the realization `j₀` (clause 2) and isotypy (clause 3).
  Its part 2 gives the local twisted intertwiners. These data are chosen at all places at once
  (`choose`).
- `exists_summand_factorization`, applied with `E = S` and the compactness of
  `isCompactOperator_cuspidalIntegrated`, gives clauses 4–9.
- For clause 10, the twisting operator `I_Θ` maps `P` into `P` by hypothesis. Its restriction
  `IP = IsotypicTrace.nestedRestrict S P I_Θ` (`nestedRestrict_val`) preserves norms
  (`norm_twistOperator_apply`) and twists the restricted action by `Θ`
  (`nestedRestrict_covariant` with `IsotypicTrace.twistOperator_quotientL2RightTranslate`).
  The part 2 of `groupSchemeCuspidalIsotypicTraceFactorization` at each place gives bijective
  `θ p`-twisted endomorphisms `Av p` of `ρ p`. The twisted clause of
  `exists_summand_factorization` then applies, and `nested_compression_comp` identifies the
  target's compression `BP` of `R(f) ∘ I_Θ` with `RPf ∘ IP`.

The generic theorem `exists_summand_factorization` is stated for an arbitrary Hilbert space `E`
so that its elaboration does not unfold the concrete `L²` submodule `S`. The concrete theorem
only assembles its inputs, under `maxHeartbeats 1000000`. The theorem's axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Dependencies

- `Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationStatement`: the
  statement proved.
- `Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof`:
  `groupSchemeCuspidalIsotypicTraceFactorization` (local factors, realizations, isotypy, local
  twisted intertwiners).
- `Langlands.TraceFormula.RestrictedTensor.Twisted` and its imports
  `Langlands.TraceFormula.RestrictedTensor.*` (modules `AdelicSplitting`, `ProductIntegration`,
  `FiniteProductIntegration`, `UnitaryOccurrence`, `Tail`, `LocalOperator`, `LocalTrace`,
  `Projection`, `TailProjection`, `Split`, `Unramified`, `LocalProduct`, `Ramification`,
  `AlmostUnramified`, `Archimedean`, `Trace`, `Twisted`): the generic restricted tensor product
  arguments, each explained on its own page.
- `Langlands.TraceFormula.IsotypicTrace.RestrictAction` and
  `Langlands.TraceFormula.IsotypicTrace.TwistCovariance`: restriction of actions and of the
  twisting operator to `P`.
- `Langlands.Automorphic.GroupSchemeCuspDisplacement` and
  `Langlands.Automorphic.GroupSchemeQuotientL2ConvolutionOscillation`: the compactness
  argument.

The proof does not use the invariant trace formula or any cyclic base change statement.

## Correspondence with the sources

The statement page explains why the statement is true through Flath's Hilbert restricted tensor
product decomposition (D. Flath, *Decomposition of representations into tensor products*, Proc.
Sympos. Pure Math. 33, part 1 (1979), registered `flath-1979-tensor-products`, Theorem 4,
printed p. 182) and the multiplicativity of traces of tensor products. The implemented proof
follows a different route that avoids tensor products and type I arguments:

- Flath's unramified vectors `ξ_v` correspond to the vectors `w p`, and the projections onto
  `ℂ ξ_v` correspond to the Hecke operators of the normalized indicators of `U p`. That their
  fixed lines are one-dimensional at almost all places (Flath, Theorem 2, printed p. 181) is
  `finite_finrank_fixedVectors_ne_one`. It is proved with a compact self-adjoint operator and a
  dimension count instead of the commutativity of spherical Hecke algebras.
- The archimedean factor `π_∞` corresponds to `σ` on `M₀`. Under Flath's decomposition,
  `M₀` is the subspace of vectors `x ⊗ ⊗_{p ∈ Ebad} w p ⊗ ⊗_{v ∉ Ebad} ξ_v` with `x` in the
  space of `π_∞`.
- The trace identity of the statement page, step 4, is proved by
  `exists_unitTrace_factorization` place by place. The constant `c` is the ratio of `ν` to the
  product of `μinf` and the local measures, as on the statement page (`exists_uniformTailSplit`).
- The twisted identity has two normalizations in the sources. In J. Arthur and L. Clozel,
  *Simple algebras, base change, and the advanced theory of the trace formula*, Ann. of Math.
  Stud. 120 (1989), registered `arthur-clozel-1989-base-change`, Chapter 1, §6.3, printed
  p. 56, the global twisting operator preserves the Whittaker functional and is therefore the
  tensor product of the Whittaker-normalized local intertwining operators. In G. Henniart and
  B. Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
  nulle*, Mém. SMF 124 (2011), registered
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, II.6.4, printed
  p. 120, the restriction of the twisting operator is a tensor product of local isomorphisms
  that are the identity on the spherical fixed vectors at almost every place. II.6.10, printed
  p. 126, uses this identity to equate the twisted and untwisted local traces outside its
  finite set `S`. The local operators `A p` of the implemented proof are normalized in the
  manner of Henniart–Lemaire: off `Ebad'` they fix every `U p`-fixed vector (clause 10). The
  implemented proof does not show that `IP` is a scalar multiple of a tensor product of local
  intertwiners. The global operator enters directly through `Ainf`, whose definition contains
  `IP`. So no scalar `λ` appears, and the constant `c'` is, like `c`, a constant `κ > 0` given
  by `exists_localProd_split`.
