# Trace factorization with unit tails

This module proves the trace identity behind Flath's restricted tensor product decomposition
(D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
part 1 (1979), 179–183). The trace of `f = finf ⊗ (⊗_{p ∈ Σ} fs p) ⊗ (⊗_{p ∉ Σ} 1_{U p})` is a
constant times the archimedean trace times the product of the local characters. The proof uses
the archimedean factor `σ` of the module `Archimedean` and does not build a tensor product.

## Local and integrated operators

`isSmoothFiniteRank_integratedAction`: for a smooth representation `ρ` of a locally profinite
group (Hausdorff, locally compact, totally disconnected) with a Haar measure, the Hecke action
`ρ(f)` of a Schwartz–Bruhat function `f` satisfies `IsSmoothFiniteRank`. That is, for some compact open
subgroup `K`, it takes values in `V^K` and is right `K`-invariant. Take a compact open subgroup
`K` under which `f` is bi-invariant (`commonCompactOpenBiInvariance`). Then `ρ(f)` has values in
the `K`-fixed vectors (`integratedAction_mem_fixedVectors`). It is right `K`-invariant, because
`f * e_K = f` for the normalized indicator `e_K` and `ρ(e_K) ρ(k) = ρ(e_K)` for `k ∈ K`. The
lemma does not claim finite algebraic rank. That needs admissibility of `ρ` (finite-dimensional
`V^K`). Without it the rank can be infinite: for the trivial group acting trivially on an
infinite-dimensional space, the normalized indicator acts as the identity.

Let `σ` be an isometric action of a group `M` with a measure `μM` on a complex Hilbert space,
with almost everywhere strongly measurable orbit maps, and let `f` be a `μM`-integrable
function on `M`.

* `integratedIsometricAction_comm`: a bounded operator commuting with every `σ g` commutes
  with the integrated operator `σ(f)`. The operator is moved inside the Bochner integral
  (`ContinuousLinearMap.integral_comp_comm`).
* `integratedIsometricAction_restrict`: let `P` be a complete `σ`-invariant subspace such that
  the restricted action on `P` (which is isometric) has almost everywhere strongly measurable
  orbit maps. Then the integrated operator of the restricted action is the restriction of
  `σ(f)` to `P`. The inclusion of `P` is moved inside the integral in the same way.

## The trace identity

Setting: the setting and hypotheses of `unitProjection` in `Archimedean`. `G` is an affine
group scheme locally of finite type over a number field `F`; the groups `G(F_p)` at the finite
places are locally compact and totally disconnected, with their Borel measurable structures,
compact open subgroups `U p` and Haar measures `μp p`. `π` is an isometric action of `G(𝔸_F)`
with continuous orbit maps on a Hilbert space `E`, and the `ρ p` are irreducible admissible
representations whose occurrences separate operators. The rank-one maps `ψ p ⊗ w p` satisfy
`IsSmoothFiniteRank` and `ψ p (w p) = 1`, and for `p ∉ Ebad` they are the Hecke action of the
normalized indicator of `U p`. `μinf` is a measure on the archimedean group `G(F_∞)` and
`finf` a `μinf`-integrable function.

`unitIntegrated`: the operator `σ(finf) = ∫ finf(g) σ(g) dμinf(g)` on `M₀`, where `σ` is the
archimedean action `unitAction`.

`archIntegrated`: the operator `X = π(finf) = ∫ finf(g) π(g) dμinf(g)` on `E` of the
archimedean action `π ∘ ofInfinite`. By `archIntegrated_ofPlace` it commutes with the action
`π(ofPlace p g)` of every finite place (`integratedIsometricAction_comm`, as the archimedean and
finite factors commute).

`unitCodRestrict` and `unitCompress`: for an operator `B` on `E` with `Q ∘ B = B`, where `Q` is
the unit projection, `B` takes values in `M₀ = range Q`. `unitCodRestrict` is `B` with codomain
`M₀`, and `unitCompress` is its restriction `M₀ → M₀` (`unitCompress_apply`: on `m ∈ M₀` it is
`B m`).

`trace_archIntegrated_comp`: if `σ(finf)` is trace class and `Q ∘ B = B`, then `X ∘ B` is trace
class with trace `tr (σ(finf) ∘ B|_{M₀})`. Write `ι : M₀ → E` for the inclusion and `B'` for
`unitCodRestrict B`. Then `X ∘ B = (ι ∘ σ(finf)) ∘ B'` by `integratedIsometricAction_restrict`.
Cyclicity of the trace (`operatorTraceCyclicity`) moves `B'` to the right of `ι`, and
`B' ∘ ι = unitCompress B`.

`isTraceClass_localProd_comp`: if `σ(finf)` is trace class, `Σ ⊇ Ebad` is finite, and the `z p`
for `p ∈ Σ` are smooth of finite rank with `(ψ p ⊗ w p) ∘ z p = z p`, then
`(∏_{p ∈ Σ} Y_p(z p)) ∘ X ∘ E_Σ` is trace class, where `E_Σ` is the tail projection. Write
`Z = ∏ Y_p(z p)` and `Le = ∏ Y_p(ψ p ⊗ w p)`. Then `Le ∘ E_Σ = Q`
(`unitProjection_eq_of_subset`) and `Le ∘ Z = Z` (`localProd_comp_localProd`). `X` and `E_Σ`
commute with the action of `G(F_p)` for `p ∈ Σ`, hence with `Z`
(`localProd_commute_of_commute`), and `E_Σ² = E_Σ`. So
`Z ∘ X ∘ E_Σ = (X ∘ Q) ∘ (Z ∘ E_Σ)`, and `X ∘ Q` is trace class by `trace_archIntegrated_comp`
with `B = Q`.

`exists_localProd_split`: assume that the `U v` are compact and form a uniformly integral family
(`IsUniformlyIntegral`), that every adelic point has its `v`-component in `U v` for almost all
`v`, that `μp p (U p) = 1` for `p ∉ Ebad`, and that `μinf` and `ν` are Haar measures. Then there
is a real `κ > 0`, independent of `Σ`, such that for every finite `Σ ⊇ Ebad`, every
`μinf`-integrable `finf` and all Schwartz–Bruhat functions `fs p` for which
`f = finf(g_∞) · ∏_{p ∈ Σ} fs p (g_p) · 1[g_v ∈ U v for all v ∉ Σ]` is `ν`-integrable,

`π(f) = κ · (∏_{p ∈ Σ} Y_p (ρ p (fs p))) ∘ X ∘ E_Σ`.

This is `exists_uniformTailSplit`, with the Hecke operators of the `fs p` written as the local
operators of the `ρ p (fs p)` (`localOperator_integratedAction`).

`exists_unitTrace_factorization`: assume

* the `U v` are compact and form a uniformly integral family (`IsUniformlyIntegral`);
* every adelic point has its `v`-component in `U v` for almost all `v`;
* `μp p (U p) = 1` for `p ∉ Ebad`;
* `μinf` and `ν` are Haar measures.

Then there is a real `κ > 0` with the following property. Let `Σ ⊇ Ebad` be finite, let `finf`
be `μinf`-integrable with `σ(finf)` trace class, and let `fs p` be Schwartz–Bruhat functions.
If `f = finf(g_∞) · ∏_{p ∈ Σ} fs p (g_p) · 1[g_v ∈ U v for all v ∉ Σ]` is `ν`-integrable, then
`π(f)` is trace class with

`tr π(f) = κ · tr σ(finf) · ∏_{p ∈ Σ} Character.distribution (μp p) (ρ p) (fs p)`.

Proof.

1. `exists_localProd_split` gives `κ > 0`, independent of `Σ`, with
   `π(f) = κ · (∏_{p ∈ Σ} Y_p (y p)) ∘ X ∘ E_Σ`. Here `X = π(finf)` is the integrated
   archimedean operator, `E_Σ` the tail projection, and `y p = ρ p (fs p)`.
2. `X` and `E_Σ` commute with the action of `G(F_p)` for `p ∈ Σ`, so they commute with every
   product of local operators at `Σ` (`localProd_commute_of_commute`).
3. By `trace_archIntegrated_comp` with `B = Q`, `X ∘ Q` is trace class with trace
   `tr σ(finf)`, since `Q` restricts to the identity of `M₀`.
4. Apply `localProd_trace` with the untwisted data (identity automorphisms) to
   `L = X ∘ E_Σ` and the list `Σ.toList`. Its trace-class hypothesis is
   `isTraceClass_localProd_comp`. The lemma gives
   `tr ((∏ Y_p (y p)) ∘ L) = (∏_{p ∈ Σ} tr (y p)) · tr (Le ∘ L)` with
   `Le = ∏ Y_p(ψ p ⊗ w p)`.
5. Finally `Le ∘ X ∘ E_Σ = X ∘ Le ∘ E_Σ = X ∘ Q`, of trace `tr σ(finf)` by step 3. Each
   `tr (y p)` is `Character.distribution (μp p) (ρ p) (fs p)` (`distribution_apply`). The
   scalar `κ` comes out of the trace (`operatorTrace_smul`).
