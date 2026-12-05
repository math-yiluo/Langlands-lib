# Traces of products of local operators

The module works in the setting of `LocalOperator`: an action `π` of a group `A` by isometries
on a complex Hilbert space `E`, a homomorphism `ι : Gv → A` from a second countable topological
group with a Haar measure, with continuous orbit maps `y ↦ π (ι y) x`, an irreducible
admissible representation `ρ` of `Gv` on `V` whose occurrences in `E` separate operators
(`OccurrencesSeparate`), and the local operators `Y y` of smooth finite-rank endomorphisms `y`
of `V`, characterized by `Y y ∘ J = J ∘ y` for every occurrence `J`.

## Trace lemmas

`isTraceClass_sum_and_trace`: a finite sum of trace-class operators is trace class with the
sum of the traces. `operatorTrace_comp_comm`: for trace-class `T`, both `X ∘ T` and `T ∘ X`
are trace class with the same trace (the Library's `operatorTraceCyclicity` with one factor
the identity).

## Smooth finite-rank endomorphisms

Composites and sums of smooth finite-rank endomorphisms are smooth of finite rank
(`IsSmoothFiniteRank.comp`, `IsSmoothFiniteRank.add`), and so is `y ∘ Aρ⁻¹` for smooth
finite-rank `y` and a `θ`-twisted automorphism `Aρ` of `ρ`, where `θ` is a topological
automorphism of `Gv` and `Aρ` a linear automorphism of `V` with `Aρ ρ(g) = ρ(θ g) Aρ`
(`IsSmoothFiniteRank.comp_symm`).
In particular a smooth rank-one map `e = ψ ⊗ u` (`v ↦ ψ(v) u`) gives a smooth
`e' = (ψ ∘ Aρ⁻¹) ⊗ u` (`IsSmoothFiniteRank.smulRight_comp_symm`). When `ψ(u) = 1`, the vector
`u` and the functional `ψ` are invariant under a common compact open subgroup
(`IsSmoothFiniteRank.rankOne_parts`).

`PreservesSmoothFiniteRank` records preservation under `y ↦ Aρ y Aρ⁻¹` and
`y ↦ y Aρ⁻¹`. The second condition implies smooth finite rank of `e'`.
`preservesSmoothFiniteRank_of_groupAutomorphism` verifies both conditions for a
twisted automorphism using the transported compact open subgroups.

## One place

`localOperator_trace_of_preservesSmoothFiniteRank`. Let `Aρ` be a linear equivalence
satisfying `PreservesSmoothFiniteRank`. Let `e = ψ ⊗ u` satisfy `IsSmoothFiniteRank` with
`ψ(u) = 1`, and let `L`
be a bounded operator on `E` with the twisted commutation `L ∘ Y z = Y (Aρ z Aρ⁻¹) ∘ L` for
every `z` satisfying `IsSmoothFiniteRank`. Assume that `Y z ∘ L` is trace class for every `z`
that satisfies `IsSmoothFiniteRank` and `e ∘ z = z`. Then for every `y` satisfying
`IsSmoothFiniteRank` and every element `T` of `finiteRankEnd V` whose underlying endomorphism
is `y ∘ Aρ`, the operator `Y y ∘ L` is trace class and

`tr (Y y ∘ L) = tr (y ∘ Aρ) · tr (Y e' ∘ L)`,

where `e' = (ψ ∘ Aρ⁻¹) ⊗ u` and `tr (y ∘ Aρ)` denotes `FiniteRankEnd.trace T`, the trace of the
finite-rank endomorphism `y ∘ Aρ` of `V`.

Proof. Write `y = Σᵢ φᵢ ⊗ wᵢ` (`IsSmoothFiniteRank.eq_sum`) and factor each term as
`aᵢ bᵢ` with `aᵢ = ψ ⊗ wᵢ` and `bᵢ = φᵢ ⊗ u`, so that `Y y = Σᵢ Y aᵢ ∘ Y bᵢ` (local operators
are multiplicative and additive on Hecke operators). Each `bᵢ` satisfies `IsSmoothFiniteRank` and
`e ∘ bᵢ = bᵢ`, so each `Y bᵢ ∘ L` is trace class, and by cyclicity and the twisted commutation

`tr (Y aᵢ ∘ Y bᵢ ∘ L) = tr (Y bᵢ ∘ L ∘ Y aᵢ) = tr (Y (bᵢ Aρ aᵢ Aρ⁻¹) ∘ L)`.

The endomorphism `bᵢ Aρ aᵢ Aρ⁻¹` equals `φᵢ(Aρ wᵢ) · e'`, so the trace is
`φᵢ(Aρ wᵢ) · tr (Y e' ∘ L)`, and `Σᵢ φᵢ(Aρ wᵢ) = tr (y ∘ Aρ)`.

`localOperator_trace` applies this result to a twisted automorphism.

## Finitely many places

Now let the places run over a type `Pl` with decidable equality, with groups `Gv p`,
homomorphisms `ι p`, representations `ρ p` whose occurrences separate operators, and linear
equivalences `Aρ p` satisfying `PreservesSmoothFiniteRank`. Assume that
`π (ι p g)` and `π (ι q h)` commute for `p ≠ q`. For a list `l` of places,
`localProd l z` is the product `∏_{p ∈ l} Y_p (z p)` in the order of the list.

Local operators of Hecke operators at distinct places commute
(`localOperator_commute_of_ne`, for smooth `ρ p`): for Hecke operators `w` at `p` and `w'` at
`q ≠ p`, `Y_p w` commutes with every `π (ι q h)`, because the latter commutes with
`π (ι p g)`, and then `Y_q w'` commutes with `Y_p w`. Hence the local operator of a Hecke
operator at a place off `l` commutes with `localProd l z` when the `z q`, `q ∈ l`, are Hecke
operators (`localOperator_comp_localProd`).

`localProd_trace_of_preservesSmoothFiniteRank`. Let the `ρ p` be irreducible and admissible,
let `l` have no repetitions,
let `e p = ψ p ⊗ u p` satisfy `IsSmoothFiniteRank` with `ψ p (u p) = 1` for every index `p`,
and let the bounded operator `L` satisfy the twisted commutation
`L ∘ Y_p z = Y_p (Aρ p z Aρ p⁻¹) ∘ L` for every `p ∈ l` and every `z` satisfying
`IsSmoothFiniteRank`. Assume that `localProd l z ∘ L` is trace class for every family `z` such
that, for all `p ∈ l`, `z p` satisfies `IsSmoothFiniteRank` and `e p ∘ z p = z p`. Then for
`y p` satisfying `IsSmoothFiniteRank` (`p ∈ l`) and elements `T p` of `finiteRankEnd (V p)`
with underlying endomorphisms `y p ∘ Aρ p` (`p ∈ l`), the operator `localProd l y ∘ L` is trace
class and

`tr (localProd l y ∘ L) = ∏_{p ∈ l} tr (y p ∘ Aρ p) · tr (localProd l e' ∘ L)`,

with `e' p = (ψ p ∘ Aρ p⁻¹) ⊗ u p` and `tr (y p ∘ Aρ p) = FiniteRankEnd.trace (T p)`.

Proof by induction on `l`, for all `L`. For `l = p :: l'`, the operator
`Lₚ = localProd l' y ∘ L` satisfies the twisted commutation at `p` (the factors at `l'` commute
with `Y_p`), and `Y_p z ∘ Lₚ = localProd l' y ∘ (Y_p z ∘ L)` is trace class for `z` satisfying
`IsSmoothFiniteRank` and `e p ∘ z = z`, by the induction hypothesis applied to `Y_p z ∘ L`. The one-place lemma gives
`tr (Y_p (y p) ∘ Lₚ) = tr (y p ∘ Aρ p) · tr (Y_p (e' p) ∘ Lₚ)`, and the induction hypothesis
applied to `Y_p (e' p) ∘ L` evaluates the last trace.

`localProd_trace` applies this result to a family of twisted automorphisms.

This is the operator form of the factorization of the trace of a restricted tensor product
of trace-class operators into local traces; compare D. Flath, *Decomposition of
representations into tensor products*, Proc. Sympos. Pure Math. 33 (1979), Part 1,
179–183. For the twisted version, J. Arthur and L. Clozel, *Simple algebras, base change,
and the advanced theory of the trace formula*, Chapter 1, §6.3, printed p. 56, write the global
twisting operator as the tensor product of Whittaker-normalized local intertwining operators.
