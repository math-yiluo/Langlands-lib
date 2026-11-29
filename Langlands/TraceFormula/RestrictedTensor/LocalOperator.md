# Local operators of smooth finite-rank endomorphisms

Let `ρ` be a representation of a topological group `Gv` on a complex vector space `V`, and
`μ` a Haar measure on `Gv` for its Borel measurable structure.

## Smooth finite-rank endomorphisms are Hecke operators

An endomorphism `y` of `V` is *smooth of finite rank* (`IsSmoothFiniteRank`) if, for some
compact open subgroup `K`, it is right `K`-invariant (`y ∘ ρ k = y` for `k ∈ K`) and takes
values in the `K`-fixed vectors `V^K`. The definition itself does not require finite rank. For
admissible `ρ` the space `V^K` is finite-dimensional, so such a `y` then has finite rank. It is
a *Hecke operator* (`IsHeckeOperator`) if it is
the integrated action `ρ(f) = ∫ f(g) ρ(g) dμ(g)` of a test function `f`.

For an irreducible admissible `ρ`, every smooth finite-rank endomorphism is a Hecke operator
(`isHeckeOperator_of_isSmoothFiniteRank`). The key step is *corner density*
(`exists_cornerAction_eq`): every complex endomorphism `z` of the finite-dimensional space
`V^K` is the action of an element of the corner `H(G//K)` of the Hecke algebra. The space
`V^K` may be zero (for instance, the sign character of the two-element group has no fixed
vector under the whole group); the proof treats this case first and takes the zero corner
element. When `V^K ≠ 0`, it is a simple module over the corner (`isSimpleModule_fixedVectors`
from the Library). Its commutant consists of scalars by Schur's lemma, since an eigenvalue
exists on the finite-dimensional complex space `V^K`. The Jacobson density theorem
(`jacobson_density` in Mathlib), applied to a basis of `V^K`, then realizes `z` by an element
of the corner. The simplicity statement is C. J. Bushnell and G. Henniart, *The local
Langlands conjecture for GL(2)*, Chapter 1, §4.3, Proposition (1): for an irreducible smooth
representation, `V^K` is either zero or a simple `H(G, K)`-module.

If `f` realizes the restriction of `y` to `V^K`, then `ρ(f) = ρ(f * e_K) = y ∘ ρ(e_K) = y`,
where `e_K` is the normalized indicator of `K` and `y ∘ ρ(e_K) = y` because `y` is right
`K`-invariant (`apply_normalizedIndicator_of_rightInvariant`).

Hecke operators are closed under products, sums, scalar multiples and finite sums
(`isHeckeOperator_mul`, `isHeckeOperator_add`, `isHeckeOperator_smul`,
`isHeckeOperator_sum`; `ρ` smooth). For a compact open subgroup `K`, a rank-one map
`v ↦ φ(v) w` with `w ∈ V^K` and `φ` right `K`-invariant is smooth of finite rank
(`isSmoothFiniteRank_smulRight`); conversely, for admissible `ρ` every smooth finite-rank
endomorphism is a finite sum of such maps for one compact open subgroup `K`, through a basis
of `V^K` (`IsSmoothFiniteRank.eq_sum`). For a topological automorphism `θ` of `Gv`,
conjugating by a `θ`-twisted automorphism `A` of `ρ` (a linear automorphism of `V` with
`A ρ(g) = ρ(θ g) A`) preserves smooth finite rank (`IsSmoothFiniteRank.conj`).

## Local operators on a Hilbert space

Let `Gv` be second countable, let `π : A →* (E →L[ℂ] E)` be an action of a group `A` on a
complex Hilbert space `E` by isometries, and let `ι : Gv →* A` be a homomorphism with
continuous orbit maps `g ↦ π(ι g) x`. A
linear map `J : V → E` is an *occurrence* (`IsOccurrence`) if `J ∘ ρ(g) = π(ι g) ∘ J`.
`OccurrencesSeparate` says that two bounded operators agreeing on the ranges of all
occurrences are equal. It holds (`occurrencesSeparate`) when `π` preserves the inner product, every closed `π`-invariant
subspace of `E` is `0` or `E`, every element of `A` is `ι(g) c` with `c` commuting with `ι(Gv)`, `ρ` is
irreducible and some nonzero occurrence exists: by
`IsotypicTrace.exists_occurrence_decomposition` the closures of the ranges of occurrences
span a dense subspace.

`heckeOperator f` is the Bochner integral `∫ f(g) π(ι g) dμ(g)` of a test function, and for
smooth `ρ`, `heckeOperator f ∘ J = J ∘ ρ(f)` for every occurrence `J`
(`heckeOperator_occurrence`, from `IsotypicTrace.map_integratedAction`). For a Hecke operator `y`, `localOperator y` is
`heckeOperator f` for a chosen `f` with `ρ(f) = y` (and `0` for other endomorphisms), so that
`localOperator y ∘ J = J ∘ y` for every occurrence (`localOperator_occurrence`).

When `ρ` is smooth and occurrences separate operators, this identity determines
`localOperator y`, and the following hold for Hecke operators `y`, `y'`, `z`, `e`:

* `localOperator (ρ(f)) = heckeOperator f` (`localOperator_integratedAction`);
* `localOperator` is multiplicative, additive, homogeneous and commutes with finite sums
  (`localOperator_mul`, `localOperator_add`, `localOperator_smul`, `localOperator_sum`);
* every bounded `B` commuting with all `π(ι g)` commutes with `localOperator y`
  (`localOperator_commute`), since `B ∘ J` is again an occurrence;
* if `θ` is an automorphism of the group `Gv`, the bounded operator `I` satisfies
  `I ∘ π(ι g) = π(ι(θ g)) ∘ I` for all `g`, `Aρ` is a `θ`-twisted automorphism of `ρ`, and
  the conjugate `Aρ ∘ z ∘ Aρ⁻¹` of the Hecke operator `z` is again a Hecke operator, then
  `I ∘ localOperator z = localOperator (Aρ ∘ z ∘ Aρ⁻¹) ∘ I` (`localOperator_twist`), since
  `I ∘ J ∘ Aρ⁻¹` is an occurrence;
* for a rank-one Hecke operator `e = ψ ⊗ u` (`v ↦ ψ(v) u`),
  `localOperator e ∘ π(ι g) ∘ localOperator e = ψ(ρ(g) u) · localOperator e`
  (`localOperator_sandwich`).

## Nonvanishing

Assume in addition that `Gv` is locally compact, Hausdorff, totally disconnected and second
countable, so that compact open subgroups form a neighbourhood basis of `1` (van Dantzig's
theorem, `exists_compact_openSubgroup_subset`); in particular `Gv` is a nonarchimedean group
(`nonarchimedeanGroup_of_locallyProfinite`). For every `x ∈ E` and `ε > 0` there is a compact
open subgroup `K` whose normalized indicator moves `x` by at most `ε`
(`exists_heckeOperator_normalizedIndicator_near`): take `K` inside the open set of `g` with
`‖π(ι g) x − x‖ < ε` and estimate the average.

`eq_zero_of_localOperator_comp_eq_zero`: let `ρ` be irreducible and admissible, occurrences
separate operators, `e = ψ ⊗ u` satisfy `IsSmoothFiniteRank` with `ψ(u) = 1`, and `X` bounded and
commuting with all `π(ι g)`. If `localOperator e ∘ X = 0`, then `X = 0`. The proof:

1. For every smooth rank-one `φ ⊗ w`, `localOperator (φ ⊗ w) ∘ X = 0`. Indeed
   `φ ⊗ w = (ψ ⊗ w)(φ ⊗ u)` and `φ ⊗ u = (ψ ⊗ u)(φ ⊗ u)`, and `localOperator (φ ⊗ u)`
   commutes with `X`, so
   `localOperator (φ ⊗ u) ∘ X = localOperator e ∘ X ∘ localOperator (φ ⊗ u) = 0`.
2. The Hecke action of the normalized indicator of a compact open `K` is smooth of finite rank
   (`Hecke.heckeAction_group_of_rightInvariant`), hence a finite sum of smooth rank-one maps,
   so its local operator, which is `heckeOperator` of that indicator, annihilates the range of
   `X`.
3. Since these averages approximate `X x` arbitrarily well, `X x = 0`.
