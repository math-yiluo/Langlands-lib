# Twisted trace factorization with unit tails

This module proves the twisted analogue of the trace identity of the module `Trace`. Let `I` be
an isometry of `E` with a two-sided inverse that twists `π` by an automorphism `Θ` of `G(𝔸_F)`.
Then the trace of `π(f) ∘ I` is a constant times an archimedean twisted trace times the product
of the local twisted distributions. This is the twisted form of the factorization behind
Flath's restricted tensor product decomposition (D. Flath, *Decomposition of representations
into tensor products*, Proc. Sympos. Pure Math. 33, part 1 (1979), 179–183). In the sources
for cyclic base change the global twisting operator is a tensor product of local intertwiners,
with two different normalizations:

* J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Stud. 120 (1989), Chapter 1, §6.3, printed p. 56: the twisting
  operator `I_σ` preserves the Whittaker functional `λ`, so `λ` and `I_σ` decompose as tensor
  products `⊗ λ_v` and `⊗ I_{σ,v}` such that `I_{σ,v}` preserves `λ_v` at every place. Thus
  `I_σ` is the tensor product of the Whittaker-normalized local intertwining operators.
* G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.6.4, printed p. 120: the operator `I_σ`
  restricts to an isomorphism `A_Π` that is a tensor product of local isomorphisms `A_{Π_v}`,
  and at almost every place `A_{Π_v}` is the identity on the `K_{E_v}`-fixed vectors. In
  II.6.10, printed pp. 125–126, this identity gives
  `tr(Π_v(φ_v) ∘ A_{Π_v}) = tr(Π_v(φ_v))` for `v` outside the finite set `S` and
  bi-`K_{E_v}`-invariant `φ_v`, so outside `S` the twisted and untwisted local traces agree.

The local operators `Aρ p` of this module are normalized in the manner of Henniart–Lemaire:
`exists_unitTwistedTrace_factorization` assumes `Aρ p (w p) = w p` for `p ∉ Ebad'`. As in
`Trace`, the proof works with products of local operators and does not build a tensor product.
The global operator `I` is not shown to be a tensor product. The local intertwiners `Aρ p`
enter in two ways. Each finite factor of the identity is the local twisted distribution, the
trace of
`ρ p (fs p) ∘ Aρ p`. The archimedean twisted intertwiner `Ainf` is built from the global
operator `I` and the twisted rank-one operators `(ψ p ∘ Aρ p⁻¹) ⊗ w p` at the places of a
finite set `Ebad'`.

## Local lemmas

Let `ρ` be a representation of a locally profinite group `Gv` (a Hausdorff, locally compact,
totally disconnected topological group) with a Haar measure, and `K` an open subgroup.

* `isRankOneAt_of_eq_heckeAction`: let `ρ` be smooth and `K` compact, and let `ψ ⊗ u` be a
  rank-one endomorphism with `ψ u = 1` that equals the Hecke action of the normalized indicator
  `e_K` of `K`.
  Then it is `K`-rank-one: `u = ρ(e_K) u` is `K`-fixed, and `ψ` is right `K`-invariant because
  `ρ(e_K) ρ(k) = ρ(e_K)` for `k ∈ K`.
* `IsRankOneAt.comp_symm`: let `θ` be a topological automorphism of `Gv` with
  `θ x ∈ K ↔ x ∈ K` for all `x`, and let `A` be a `θ`-twisted automorphism of `ρ`, that is a
  linear automorphism of the space of `ρ` with `A ∘ ρ(g) = ρ(θ g) ∘ A` for all `g`. If `ψ ⊗ u`
  is `K`-rank-one, so is `(ψ ∘ A⁻¹) ⊗ u`.

## Algebra of twisted composites

* `comp_twist_comp`: let `L`, `L'`, `M`, `P`, `J₁`, `J₂` be bounded operators on a complex
  normed space with `P ∘ P = P`. If `J₁ ∘ L' = M ∘ J₁`, `J₁ ∘ P = P ∘ J₁` and
  `P ∘ M = M ∘ P`, then `(L ∘ P ∘ J₁) ∘ (L' ∘ P ∘ J₂) = (L ∘ M) ∘ P ∘ (J₁ ∘ J₂)`.
* `localProd_twist`: in the setting of the module `LocalProduct` (a norm-preserving action `π`
  of a group `A` on a Hilbert space, homomorphisms `ι_p` into `A` with continuous orbit maps,
  smooth representations `ρ p` whose occurrences in `π ∘ ι_p` separate), let `φ_p` be a
  topological automorphism of the local group and `B p` a `φ_p`-twisted automorphism of `ρ p`,
  for every index `p`, and let `J` be a bounded operator with
  `J ∘ π(ι_p g) = π(ι_p (φ_p g)) ∘ J` for every index `p` and every `g`. Let `l` be a list and
  let `z p`, for `p ∈ l`, be Hecke operators whose conjugates `B p ∘ z p ∘ B p⁻¹` are again
  Hecke operators. Then
  `J ∘ ∏_{p ∈ l} Y_p(z p) = (∏_{p ∈ l} Y_p(B p ∘ z p ∘ B p⁻¹)) ∘ J`. The proof is induction on
  `l` with the one-place lemma `localOperator_twist`.

## The twisted operators

The setting is that of `unitProjection` in `Archimedean`. There `Q` is the unit projection,
`M₀ = range Q` the unit space and `σ` the archimedean action on `M₀`.

`unitTwist`: for linear automorphisms `B p` of the `V p`, a finite set `S` of places and a
bounded operator `J`, this is `D = (∏_{p ∈ S} Y_p((ψ p ∘ B p⁻¹) ⊗ w p)) ∘ E_S ∘ J`, where `E_S`
is the tail projection.

In the next three items `φ_p` is a topological automorphism of `G(F_p)` and `B p` is a
`φ_p`-twisted automorphism of `ρ p`, that is `B p ∘ ρ p (g) = ρ p (φ_p g) ∘ B p`, for every
finite place `p`. This covariance is a hypothesis of each of the three statements.

* `unitProjection_comp_unitTwist`: if `S ⊇ Ebad`, then `Q ∘ D = D` for every bounded `J`. Here `Q = (∏_{p ∈ S} Y_p(ψ p ⊗ w p)) ∘ E_S`
  (`unitProjection_eq_of_subset`), `E_S` commutes with the local products and is idempotent, and
  `(ψ p ⊗ w p) ∘ ((ψ p ∘ B p⁻¹) ⊗ w p) = (ψ p ∘ B p⁻¹) ⊗ w p` because `ψ p (w p) = 1`
  (`localProd_comp_localProd`).
* `unitTwist_comp_unitTwist`: suppose moreover that
  `J₁ ∘ π(ofPlace p g) = π(ofPlace p (φ_p g)) ∘ J₁` for every finite place `p` and every `g`,
  that `J₁` commutes with `E_S`, and that `J₁ ∘ J₂ = id`. Then the twisted operators of `B` and
  `J₁` and of `B⁻¹` and `J₂` compose to `(∏_{p ∈ S} Y_p(ψ p ⊗ w p)) ∘ E_S`. The proof uses
  `localProd_twist`, `comp_twist_comp` and `localProd_comp_localProd`. Moving `J₁` past the
  second product conjugates its factors by `B p`. Then, place by place, with
  `e' = (ψ p ∘ B p⁻¹) ⊗ w p` and `e'' = (ψ p ∘ B p) ⊗ w p`, the local composite is
  `e' ∘ (B p ∘ e'' ∘ B p⁻¹) = ψ p ⊗ w p`. Indeed `B p ∘ e'' ∘ B p⁻¹` sends `v` to
  `ψ p (v) · B p (w p)`, and `e'` sends this to `ψ p (v) · ψ p (w p) · w p = ψ p (v) · w p`.
* `unitTwist_ofInfinite`: let `θinf` be an automorphism of the archimedean group. If
  `J ∘ π(ofInfinite g) = π(ofInfinite (θinf g)) ∘ J` for all `g`, then `D` (formed with the
  `φ_p`-twisted automorphisms `B p`, a finite set `S` and `J`) satisfies the same relation.
  The archimedean action commutes with the local products of Hecke operators
  (`act_ofInfinite_comm`) and with `E_S` (`tailProjection_ofInfinite`).
* `twistRankOne_eq`: let `Aρ p` be `θ_p`-twisted automorphisms of the `ρ p`, and let
  `Ebad' ⊇ Ebad` be a finite set. Assume `θ_p x ∈ U p ↔ x ∈ U p` for all `x` (written
  `θ_p (U p) = U p` below) and `Aρ p (w p) = w p`, for `p ∉ Ebad'`. Then `(ψ p ∘ Aρ p⁻¹) ⊗ w p = ψ p ⊗ w p` for `p ∉ Ebad'`. Write
  `e = ψ p ⊗ w p` and `e' = (ψ p ∘ Aρ p⁻¹) ⊗ w p`. For `p ∉ Ebad` the operator `e` is the Hecke
  action of the normalized indicator of `U p`, so `ψ p ⊗ w p` is `U p`-rank-one
  (`isRankOneAt_of_eq_heckeAction`), and hence so is `e'` (`IsRankOneAt.comp_symm`, using
  `θ_p (U p) = U p`). In particular `ψ p ∘ Aρ p⁻¹` is right `U p`-invariant, so
  `e' ∘ e = e'` by `smulRight_mul_heckeAction`. On the other hand the rank-one product gives
  `e' ∘ e = ψ p (Aρ p⁻¹ (w p)) · e = ψ p (w p) · e = e`, because `Aρ p⁻¹ (w p) = w p` and
  `ψ p (w p) = 1`. Hence `e' = e`.

`unitTwistAction`: the archimedean twisted intertwiner `Ainf : M₀ → M₀`, defined for
`θ_p`-twisted automorphisms `Aρ p` of the `ρ p`, a finite set `Ebad' ⊇ Ebad` and a bounded
operator `I`. It is the restriction
to `M₀` of `D = (∏_{p ∈ Ebad'} Y_p((ψ p ∘ Aρ p⁻¹) ⊗ w p)) ∘ E_{Ebad'} ∘ I`, which takes values in
`M₀` by `unitProjection_comp_unitTwist` (`unitCompress`). `unitTwistAction_apply` states that it
acts by `D`.

## Twist data

Let `Tw` be an automorphism of the group `G(𝔸_F)`, `θ_v` topological automorphisms of the
`G(F_v)` at the finite places and `θinf` an automorphism of the archimedean group, such that
`Tw` acts as `θ_v` at each finite place and as `θinf` at infinity, both on components
(`atPlace`, `infinite`) and on embedded points (`ofPlace`, `ofInfinite`). Let `I` be a
norm-preserving bounded operator on `E` with two-sided inverse `Iinv` and
`I ∘ π(a) = π(Tw a) ∘ I` for all `a`. Let `Aρ p` be `θ_p`-twisted automorphisms of the `ρ p`
and `Ebad' ⊇ Ebad` a finite set with `θ_p x ∈ U p ↔ x ∈ U p` for all `p ∉ Ebad'` and all `x`.
Each item below uses the part of these data that its Lean statement lists.

* `twist_mem_compactTail_iff`: for `S ⊇ Ebad'`, `Tw` preserves the compact tail subgroup `K^S`
  (`mem_compactTail_twist_iff`).
* `twist_comp_tailProjection` and `twistInv_comp_tailProjection`: for `S ⊇ Ebad'`, `I` and
  `Iinv` commute with `E_S` (`tailProjection_twist`). `Iinv` is also norm-preserving and twists
  `π` by `Tw⁻¹`.
* `unitTwistAction_bijective`: `Ainf` is bijective. Its inverse is the restriction to `M₀` of
  `(∏_{p ∈ Ebad'} Y_p((ψ p ∘ Aρ p) ⊗ w p)) ∘ E_{Ebad'} ∘ Iinv`. Both composites are
  `(∏_{p ∈ Ebad'} Y_p(ψ p ⊗ w p)) ∘ E_{Ebad'} = Q` by `unitTwist_comp_unitTwist`, and `Q` is
  the identity on `M₀`.
* `unitTwistAction_intertwine`: `Ainf ∘ σ(g) = σ(θinf g) ∘ Ainf`, by `unitTwist_ofInfinite`.

## The twisted trace identity

`exists_unitTwistedTrace_factorization`: keep the twist data above and make the hypotheses of
`exists_unitTrace_factorization` on `U`, `μp`, `μinf` and `ν`: the family `U` is uniformly
integral (`IsUniformlyIntegral` of its extension by the full archimedean groups), every adelic
point has its component in `U v` at all but finitely many finite places `v`, `μp p (U p) = 1`
for `p ∉ Ebad`, and `μinf`, `ν` are Haar measures on the archimedean group and on `G(𝔸_F)`.
Assume moreover `Aρ p (w p) = w p` for `p ∉ Ebad'`. Then there is a real
`κ > 0` with the following property. Let `places ⊇ Ebad'` be finite, let `finf` be
`μinf`-integrable with `σ(finf)` trace class, and let `fs p` be Schwartz–Bruhat functions. If
`f = finf(g_∞) · ∏_{p ∈ places} fs p (g_p) · 1[g_v ∈ U v for all v ∉ places]` is
`ν`-integrable, then `π(f) ∘ I` is trace class with

`tr (π(f) ∘ I) = κ · tr (σ(finf) ∘ Ainf) · ∏_{p ∈ places} twistedDistribution (μp p) (ρ p) (Aρ p) (fs p)`,

where `twistedDistribution` is the trace of `ρ p (fs p) ∘ Aρ p`. The statement only asserts the
existence of `κ`; the proof takes the constant supplied by `exists_localProd_split`.

Proof.

1. `exists_localProd_split` gives `π(f) = κ · (∏_{p ∈ places} Y_p(y p)) ∘ X ∘ E` with
   `y p = ρ p (fs p)`, `X = π(finf)` the integrated archimedean operator (`archIntegrated`) and
   `E` the tail projection of `places`.
2. Apply the list trace lemma `localProd_trace` with the twist data `θ`, `Aρ` to
   `L = X ∘ E ∘ I` and the list of `places`. Its intertwining hypothesis
   `L ∘ Y_p(z) = Y_p(Aρ p ∘ z ∘ Aρ p⁻¹) ∘ L` holds because `I` twists the local operators
   (`localOperator_twist`) and `X` and `E` commute with them (`localOperator_commute`). Its
   trace-class hypothesis follows from `isTraceClass_localProd_comp` composed with `I`
   (`isTraceClass_precomp`). The lemma gives
   `tr ((∏ Y_p(y p)) ∘ L) = (∏_{p ∈ places} tr (y p ∘ Aρ p)) · tr (Le' ∘ L)` with
   `Le' = ∏_{p ∈ places} Y_p((ψ p ∘ Aρ p⁻¹) ⊗ w p)`.
3. By `twistRankOne_eq`, outside `Ebad'` the factors of `Le'` are the Hecke operators of the
   normalized indicators of the `U p`. So `Le' ∘ E = (∏_{p ∈ Ebad'} …) ∘ E_{Ebad'}`
   (`localProd_comp_tailProjection_of_subset`), and `Le' ∘ E ∘ I = D`.
4. `X` commutes with `Le'`, so `Le' ∘ L = X ∘ D`. By `trace_archIntegrated_comp` with `B = D`
   (`Q ∘ D = D`), its trace is `tr (σ(finf) ∘ Ainf)`.
5. The scalar `κ` comes out of the trace (`operatorTrace_smul`), and each
   `tr (y p ∘ Aρ p)` is `twistedDistribution (μp p) (ρ p) (Aρ p) (fs p)`
   (`twistedDistribution_apply`).

## Conjugation of local operators

`ConjugatesLocalOperators` asserts that `I ∘ Y_p(z) = Y_p(Aρ p z Aρ p⁻¹) ∘ I` for
each smooth finite-rank endomorphism `z` at each finite place `p`.
`exists_unitTwistedTrace_factorization_of_localCovariance` uses this equation together
with `PreservesSmoothFiniteRank` for each `Aρ p` and equality of the two rank-one maps
outside `Ebad'`. The proof uses `localProd_trace_of_preservesSmoothFiniteRank` in
step 2 and the assumed equality of the rank-one maps in step 3. The version for a
group automorphism supplies the conjugation equation through `localOperator_twist`
and the rank-one equality through `twistRankOne_eq`.

The range calculation for `D` and its equivariance at infinity use smooth finite
rank of the modified rank-one maps. The composition calculation also uses
`ConjugatesLocalOperators` for the first operator and commutation of that operator
with the tail projection. These conditions suffice for the same calculations with
character intertwiners.
