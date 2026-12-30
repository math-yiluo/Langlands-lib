# Globalization of a supercuspidal representation of `GL_n`, unramified at all other finite places

This module states a fixed-field variant of Arthur's Lemma 2.3.3 for one general
linear factor. It does not prove it.

J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, Lemma 2.3.3 (p. 84).
Arthur attributes the lemma to Henniart, Shahidi and Vignéras. One can choose
the global field `Ḟ` and the valuation `u` of Lemma 2.3.2 so that each local factor
`π_i ∈ Π_scusp(GL(N_i))` also has a global analogue, namely a cuspidal automorphic
representation `π̇_i` of `GL(N_i)` over `Ḟ` with `π_i = π̇_{i,u}` such that for any
`v ∉ S_∞(u)` (the archimedean places together with `u`) `π̇_{i,v}` has a vector fixed by a
maximal compact subgroup of `GL(N_i, Ḟ_v)`. Arthur notes that the lemma follows from the
existence of a Whittaker model, and that in this form it is Proposition 5.1 of Shahidi's
paper [Sha4] (F. Shahidi, *A proof of Langlands' conjecture on Plancherel measures;
complementary series for p-adic groups*, Ann. of Math. 132 (1990)), which applies to a generic
representation of any quasi-split group.

## Setting

The global group data are those of the Library's cuspidal spectrum of `GL_n`, as in
`Langlands.TraceFormula.GeneralLinearSupercuspidalGlobalizationStatement`. Let `K : Type u` be a
number field, `n : ℕ` and `GLₙ = GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)`
(affine and smooth by `GroupScheme.GeneralLinear.isAffine_groupScheme` and
`GroupScheme.GeneralLinear.smoothStatement`, installed as local instances). The data are
`hPD : ParabolicDynamicStatement`, `hG : IsConnectedReductive GLₙ`, a commutative group scheme
`T` over `Spec K` with a central map `i : T.toGrp ⟶ GLₙ` (`hc`) whose character restriction is
injective (`hi`) with finite-index image, an isomorphism
`e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I` for a finite type `I`, and right
invariance of `Measure.haar` on `normOneSubgroup K GLₙ`. Then
`S = fullAEL2CuspidalSubmodule K GLₙ hPD hG T i hi I e hc` is the cuspidal subspace of
`L²(GL_n(K) A⁺ \ GL_n(𝔸_K))`, where `A⁺` is the positive real subgroup of the central torus,
and `πc = fullAEL2CuspidalBoundedRightAction K GLₙ hPD hG T i hi I e hc` is the right action
of `GL_n(𝔸_K)` on `S`.

Local data: `u : Langlands.Global.FinitePlace K`, a prime `p`, a `p`-adic field
`F : PadicField p`, and a ring isomorphism `eu : F ≃+* K_u` (`K_u = placeCompletion K (.inr u)`).

- `incl_u : GL_n(F) →* GL_n(𝔸_K)` applies `eu` to the matrix entries
  (`Matrix.GeneralLinearGroup.map`), passes to the group-scheme points over `K_u` by the inverse
  of `GroupScheme.GeneralLinear.affinePointsHomeomorph`, and inserts the `u`-component by
  `ofPlace K GLₙ (.inr u)`.
- For a finite place `v`, `incl v : GL_n(K_v) →* GL_n(𝔸_K)` is the same insertion without
  `eu`, and `GL_n(𝒪_v)` is `FiniteAdelicGL.localIntegral K n v` (integral entries for the matrix
  and its inverse).

## The predicate `IsUnramifiedCuspidalGlobalization`

`IsUnramifiedCuspidalGlobalization K n hPD hG T i hi I e hc u F eu ρ P Tu` takes the data above,
a representation `ρ` of `GL_n(F)` on a complex vector space `W`, a submodule `P` of `S` and a
linear map `Tu : W → P`. It is the conjunction of:

- `P` is closed, nonzero and `πc`-invariant;
- every closed `πc`-invariant `Q ≤ P` is `⊥` or `P`, so `P` is an irreducible summand of the
  cuspidal spectrum;
- (component at `u`) `Tu ≠ 0` and `Tu (ρ g y) = πc (incl_u g) (Tu y)` for all `g` and `y`;
- (unramified outside `u` and the archimedean places) for every `y ∈ W`, every finite place
  `v ≠ u` and every `k ∈ FiniteAdelicGL.localIntegral K n v`,
  `πc (incl v k) (Tu y) = Tu y`. The whole image of `Tu` is fixed at all these places at once.

## The statement

`GeneralLinearSupercuspidalUnramifiedGlobalizationStatement` (namespace
`Langlands.TraceFormula`) says: for all the global data above, every finite place `u`, every
`p`-adic field `F` with a ring isomorphism `eu : F ≃+* K_u` that is continuous in both
directions, and every representation `τ` of `GL_n(F)` on `W` that is irreducible
(`Representation.IsIrreducible`) and supercuspidal (`GeneralLinear.IsSupercuspidal`: smooth,
admissible, with vanishing Jacquet modules for the proper block parabolics and their
conjugates), there are

- a character `χ : Fˣ →* ℂˣ` that is unramified
  (`F.canonicalTopologicalData.IsUnramifiedCharacter χ`: trivial on the units `𝒪_Fˣ`), and
- a submodule `P` of `S` and a linear map `Tu : W → P`

with `IsUnramifiedCuspidalGlobalization K n hPD hG T i hi I e hc u F eu ρ P Tu` for the twist
`ρ = Langlands.twist (χ.comp GeneralLinear.determinant) τ = τ ⊗ (χ ∘ det)`.

## How the Lean statement renders Arthur's lemma

- **Choice of `Ḟ` and `u`.** Arthur chooses `Ḟ` and `u` together for Lemma 2.3.2 and
  Lemma 2.3.3. The Lean statement holds the number field `K` and the place `u` fixed and
  universally quantified, with `F ≅ K_u`. It can therefore be applied to the `K` and `u`
  produced by Lemma 2.3.2. Shahidi's Proposition 5.1 also places the field and
  place in the conclusion (p. 300, part (a)). The fixed-field form here is
  derived from the construction in the proof, as explained below. It allows no
  auxiliary ramified place.
- **Cuspidal automorphic representation.** `π̇_i` is rendered as an irreducible closed
  invariant subspace `P` of the cuspidal spectrum. The condition `π_i = π̇_{i,u}` is rendered by
  the nonzero `GL_n(F)`-equivariant map `Tu` from the local representation into `P`, with
  `GL_n(F)` acting through `GL_n(F) ≅ GL_n(K_u)`. Since the local representation is
  irreducible, such a map exists exactly when the smooth part of the `u`-component of `P` is
  isomorphic to it.
- **Unramified twist.** The local representation embedded at `u` is `τ ⊗ (χ ∘ det)` for an
  unramified `χ`, not `τ` itself. The Library's cuspidal spectrum is a space of functions on
  `GL_n(K) A⁺ \ GL_n(𝔸_K)`, so the central character of `P` is unitary and trivial on `A⁺`.
  This constrains the value of the central character at a uniformizer of `u`. For example,
  for `K = ℚ`, `u = p` and `n = 1`: write the idele with `p` at `p` and `1` elsewhere as the
  principal idele `p` times an idele that is a unit at every prime `ℓ ≠ p` and positive at
  infinity. A character of `ℚˣ A⁺ \ 𝔸ˣ` that is trivial on `ℤ_ℓˣ` for all `ℓ ≠ p` therefore
  takes the value `1` at that idele. So a character `τ` of `ℚ_pˣ` with `τ(p) ≠ 1` is not the
  `p`-component of such a character, and an unramified twist is needed. In Arthur's argument
  the global representation is used through the whole family `π̇_λ`, `λ ∈ 𝔞*_{M,ℂ}`. An
  unramified character of `Fˣ` has the form `|·|^s` for some `s ∈ ℂ`, so the twist at `u`
  amounts to a translation of `λ`.
- **Condition at the other finite places.** Every maximal compact subgroup of `GL_n(K_v)` is
  conjugate to `GL_n(𝒪_v)`, so a vector fixed by some maximal compact subgroup exists exactly
  when one fixed by `GL_n(𝒪_v)` exists. Arthur states the condition place by place; the Lean
  statement asks that the image of `Tu` be fixed by `GL_n(𝒪_v)` at all finite `v ≠ u` jointly.
  The two are equivalent by the tensor product theorem (Flath). The smooth `K_∞`-finite vectors
  of `P` form a restricted tensor product `⊗'_v π̇_v`. If each `π̇_v` (`v ≠ u` finite) has a
  nonzero `GL_n(𝒪_v)`-fixed vector `ξ_v`, choose a nonzero `ξ_∞` in the archimedean factor and
  an isomorphism `ι` from the local representation onto `π̇_u`. Then
  `Tu y = ξ_∞ ⊗ ι(y) ⊗ (⊗_v ξ_v)` has the joint property. Conversely, any `y` with `Tu y ≠ 0`
  gives a nonzero vector fixed at every `v ≠ u`. The joint form supplies the factorizable
  global vectors used to factor global intertwining operators at `u`.
- **Archimedean places.** The archimedean components are not constrained, as in Arthur's
  lemma.

## Keeping the field and place fixed

Shahidi's proof on pp. 300–302 begins with a number field having the required
completion. For `GL_n` the split global group is already determined. The
following adaptation uses just cuspidality and nonvanishing, so one can work
directly with a Poincaré series without prescribing a global Whittaker character.

For `n > 0` write `ω` for the central character of `τ`. Its restriction to
`𝒪_uˣ` is unitary. This compact group embeds, by insertion at `u`, in the
idele class group modulo `A⁺` and the units at all other finite places.
Indeed, a principal idele giving a relation must have the same positive
real value at all archimedean embeddings and be a unit at every finite
place. Such a number is rational, hence is `1`. The target is compact
Hausdorff by the norm-one idele class theorem, so the image is closed.
By extension of characters of closed subgroups of locally compact abelian
groups, the unit character extends to a unitary idele class character `Ω`
trivial on `A⁺` and unramified at all other finite places. The quotient
`Ω_u / ω` is unramified. Choose its unramified `n`-th root `χ` by taking
an `n`-th root of the value at a uniformizer. The twist by `χ ∘ det`
has central character `Ω_u` and is unitarizable by supercuspidality and
unitary central character. For `n = 1` the character `Ω` itself suffices.

For `n > 1` use a matrix coefficient of this twist at `u`, nonzero at the
identity, with the representation acting on the right-translated vector.
At every other finite `v` use the function supported on
`Z(K_v) GL_n(𝒪_v)` equal to `Ω_v(z)` at `z k`. This is well-defined
by unramifiedness. Take smooth tests with central character `Ω_v`, compactly
supported modulo the center and nonzero at the identity, at infinity.
As in the support argument on p. 302, one can shrink the support modulo
the center at one infinite place. In fact the product of the initial
supports modulo the center is compact in `PGL_n(𝔸_K)` and meets the
discrete `PGL_n(K)` in a finite set. Every nonidentity element of that
set is nonidentity at the chosen infinite place. Shrinking there leaves
only the identity term at `1` in the sum over `Z(K) \ GL_n(K)`.

This series is thus nonzero and square integrable modulo the center by
compact support there. The center modulo rational points and `A⁺` is
compact. Unfolding each proper constant term gives zero by the vanishing
of the unipotent integrals of the supercuspidal coefficient at `u`.
Varying its right vector gives an equivariant map into the cuspidal
spectrum, fixed under all the chosen compact groups away from `u` and
infinity. In the Hilbert direct sum decomposition, choose an irreducible
cuspidal summand on which the projection of this map is nonzero.
Equivariance of the projection preserves both properties. Thus the
field, place and finite levels can all be retained. In degree zero the
group is trivial and the constant line suffices.

## Scope

- One general linear factor at a time; for the representation `π = π_1 × ⋯ × π_r × π_-` of
  Arthur's (2.3.11), the statement is applied to each `π_i` with the same `K` and `u`.
- The global group data are universally quantified, as in the Library's other cuspidal
  spectrum statements for `GL_n`.
