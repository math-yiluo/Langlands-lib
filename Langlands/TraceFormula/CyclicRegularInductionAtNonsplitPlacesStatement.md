# Cyclic automorphic induction at two non-split supercuspidal places

`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement` is a proposition
definition. It is the existence of automorphic induction (Arthur–Clozel, Lemma III.6.4, with
Theorem III.6.2) for a cyclic extension of prime degree and a cuspidal class with
supercuspidal components at two places that do not split, whose conjugates are pairwise
non-isomorphic at the first of them. The definition is not proved in this module. The module
proves that it implies
`Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement`
(`restrictedCyclicRegularInduction_of_nonsplitPlaces`).

Its universe parameters, in order, are `uF, uE, uV, uW`: `F` lives in `uF`, `E` in `uE`, and
`uV`, `uW` are the universes of the spectral presentations over `F` and over `E`.

## The statement

**Fields.** `F` and `E` are number fields and `E` is an `F`-algebra, unramified at the
infinite places (`IsUnramifiedAtInfinitePlaces F E`: no real place of `F` becomes complex
in `E`). The additive adele quotients of `F` and `E` are compact; these instance hypotheses
are required by the vocabulary of cuspidal classes. `σ : E ≃ₐ[F] E` and a prime `l` satisfy
`IsCyclicAlgebra σ l`: `[E : F] = l`, `σ` has order `l`, and the elements of `E` fixed by
`σ` are those of `F`. So `E/F` is cyclic of degree `l` with generator `σ`.

**The places.** `v₀` and `v₁` are finite places of `F` with `v₁ ≠ v₀`. `w₀` is a place of
`E` above `v₀` and `w₁` a place of `E` above `v₁`. The hypotheses `∀ w, w = w₀` and
`∀ w, w = w₁` say that each is the only place of `E` above its place of `F`: `v₀` and `v₁` do
not split in `E`. They may be ramified.

**The class.** `T` is a cuspidal realization over `E` of index `m` (matrix rank `m + 1`) and
`P` a spectral presentation of `T`. The hypotheses are:

1. `T` has unitary central character (`HasUnitaryCentralCharacter T`);
2. the component of `P` at `w₀.1` is supercuspidal;
3. `T.isoClass` has a supercuspidal component at `w₁.1` (`IsoClass.HasSupercuspidalComponent`);
4. for every `i` with `0 < i < l` there are a cuspidal realization `U` over `E` of index `m`
   and a presentation `Q` of `U` such that the class of `U` is the conjugate of the class of
   `T` by `σ ^ i` (`IsoClass.IsGaloisConjugate`), the component of `Q` at `w₀.1` is
   supercuspidal, and its isomorphism class differs from that of the component of `P` at
   `w₀.1`.

Hypothesis 4 is the form of `CyclicWeakInductionSupercuspidalStatement`. Its local meaning is
as follows. `E/F` is Galois (`Langlands.BaseChange.IsCyclicAlgebra.isGalois_and_zpowers`).
Since `w₀` is the only place above `v₀`, each `τ ∈ Gal(E/F)` extends to a continuous
automorphism `τ_{w₀}` of the completion `E_{w₀}` over `F_{v₀}`
(`Langlands.Global.AdelicFunctoriality.uniquePlaceCompletionAutEquiv`), and `τ ↦ τ_{w₀}`
identifies `Gal(E/F)` with `Gal(E_{w₀}/F_{v₀})`. The component at `w₀` of a conjugate by `τ` is
the pullback of the component of `T` along the inverse, `T_{w₀} ∘ τ_{w₀}⁻¹`, with `τ_{w₀}⁻¹`
applied to the matrix entries
(`Langlands.Automorphic.CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_galoisConjugate`,
for irreducible components, which supercuspidal ones are). So hypothesis 4 says that
`T_{w₀} ∘ σ_{w₀}^{-i}` is not isomorphic to `T_{w₀}` for `0 < i < l`. As `i` runs over these
indices, `σ^{-i}` runs over the nontrivial elements of `Gal(E/F)`. So no nontrivial element of
`Gal(E_{w₀}/F_{v₀})` fixes the class of `T_{w₀}`
(`Langlands.Automorphic.CuspidalSpectralPresentation.hasTrivialGaloisStabilizer_of_distinct_conjugates`), and the
conjugates of `T_{w₀}` are pairwise non-isomorphic. The clause that the component of `Q` is
supercuspidal makes the inequality a statement about irreducible representations, since the
components of an arbitrary presentation need not be irreducible. Hypothesis 4 also implies that
the class of `T` is stable under no `σ ^ i`, `0 < i < l`
(`Langlands.Automorphic.CuspidalSpectralPresentation.not_isGaloisStable_of_localComponent_isoClass_ne`), which is
therefore not a separate hypothesis.

**Conclusion.** There are an index `r` and a cuspidal class `c` over `F` of index `r` with
`IsoClass.IsWeakInductionOf c T.isoClass`: `c` is weakly induced from the class of `T`
(spectral systems whose Hecke eigenvalues correspond at almost all places, as in
Arthur–Clozel, Definition III.6.1). The relation forces `r + 1 = (m + 1) l`
(`IsoClass.IsWeakInductionOf.rank_eq`).

## Comparison with the other statements

`RestrictedCyclicRegularInductionStatement` has the same conclusion for a CM field `F`, an
extension `E/F` Galois of prime degree, `v₀` a finite place different from its complex
conjugate and `v₁ = Harris.conjPlace F v₀`. Its hypotheses on `T` are hypotheses 1 to 3,
hypothesis 4 for every nontrivial element of `Gal(E/F)`, the stability of `T` under no
nontrivial element, and that `T` is a weak automorphic induction of a unitary Hecke character
of a number field over `E`. `restrictedCyclicRegularInduction_of_nonsplitPlaces` proves it
from the present statement:

- a CM field is totally complex, so every infinite place of `F` is complex and `E/F` is
  unramified at the infinite places;
- `Gal(E/F)` has prime order `[E : F]` (`IsGalois.card_aut_eq_finrank`), so it is cyclic;
  a generator `σ` gives `IsCyclicAlgebra σ [E : F]`
  (`Langlands.BaseChange.isCyclicAlgebra_of_galois_generator`);
- for `0 < i < [E : F]`, `σ ^ i ≠ 1` because `σ` has order `[E : F]`, so the restricted
  hypothesis on the nontrivial conjugates gives hypothesis 4;
- `v₀ ≠ c(v₀)` gives the two distinct places.

The CM structure, the complex conjugation, the stability hypothesis and the hypothesis on a
Hecke character are not used.

## Route

This section describes how the statement is meant to be proved. Nothing in it is proved in
this module. The Library note `notes/harris/restricted-cyclic-inputs-route.md` (part R2, steps
K5 and K6, and its paragraph on what the sources give) gives the route in more detail. Write
`n = (m + 1) l`, `G = GL_n` over `F`, `H = GL_{m+1}` over `E`, `Z ≅ GL_1` for the centre of `G`
and `κ` for the Hecke character of `F` of order `l` attached to `E` by class field theory,
trivial exactly on `F^× N_{E/F}(𝔸_E^×)`. An identification of `E` with `F^l` makes `H(𝔸_E)` a
subgroup of `G(𝔸_F)`. The group `Z(𝔸_F) = 𝔸_F^×` acts on both by scalars and is central in
both.

### The comparison of Henniart and Herb

The comparison is made in the setting of Henniart–Herb, 7.1–7.7 (printed pp. 161–169), with
fixed central characters. Fix a unitary character `χ` of `Z(𝔸_F)` trivial on `Z(F)`, and put
`χ' = χ χ₀` with `χ₀ = κ^{(m+1) l (l−1)/2}` on `Z(𝔸_F)` (7.6, p. 166). For a place `v` of `F`,
`C_c^∞(H_v, χ_v)` is the space of smooth functions on `H_v` that are compactly supported
modulo `Z(F_v)` and transform by `χ_v⁻¹` under `Z(F_v)` (7.1, p. 162); `C_c^∞(G_v, χ'_v)` is
defined in the same way with `χ'_v` (7.3, p. 163). Traces and orbital integrals use the
measures fixed in 7.1. If `Z(F_v)` acts on a representation `ρ_v` of `H_v` by `χ_v`, then
`ρ_v(f_v) = ∫_{Z(F_v)\H_v} f_v(h) ρ_v(h) dh/dz`; the same holds on `G_v` with `χ'_v`.

- Lemma 7.2 (pp. 162–163, after Deligne and Kazhdan) takes two finite places `u₁`, `u₂` of
  `F` (Henniart and Herb write `v₁, v₂`). It takes a function `f = ⊗_v f_v` on `H(𝔸_E)` with
  `f_v ∈ C_c^∞(H_v, χ_v)` at every place, equal at almost every place to the function of
  7.2 (iii) (supported on `Z(F_v) K_{H,v}`, equal to `χ_v⁻¹` on `Z(F_v)`). It requires
  (iv) that `f_{u₁}` be a linear combination of matrix coefficients of supercuspidal
  representations of `H_{u₁}`, and (v) that `f_{u₂}` be supported on the regular elliptic
  elements of `H_{u₂}` whose image in the projective group is strongly regular. Then the
  operator `r(f)` on `L²(H(E) Z(𝔸_F)\H(𝔸_E), χ)` has cuspidal image. The trace of
  `r_cusp(f)` is a sum of `vol(H_γ(E) Z(𝔸_F)\H_γ(𝔸_E)) Λ^H(f, γ)`, where
  `Λ^H(f, γ) = ∏_v Λ^H(f_v, γ)`. The index set is given below.
- Lemma 7.3 (pp. 163–165) is the analogue for `G`. It takes `φ = ⊗_v φ_v` with
  `φ_v ∈ C_c^∞(G_v, χ'_v)` and conditions (iii)–(v) at the same places. It concerns the
  operator `R_cusp(φ) ∘ I_κ` on `L²(G(F) Z(𝔸_F)\G(𝔸_F), χ')`, where `I_κ` is multiplication by
  `κ ∘ det`. Its trace is a sum of `vol(G_γ(F) Z(𝔸_F)\G_γ(𝔸_F)) Λ^G_κ(φ, γ)`, with the
  `κ`-orbital integrals `Λ^G_κ(φ, γ) = ∏_v Λ^G_κ(φ_v, γ)`, over classes represented by
  elements of `H(E)`.

**The index sets.** The lemmas, as printed, sum over the regular elliptic conjugacy classes
of `H(E)` and over the regular elliptic classes of `G(F)` represented in `H(E)`. Their proofs
integrate over the quotient by `Z(𝔸_F)`, and in the proof of 7.3 the kernel and the geometric
sum run over `Z(F)\G(F)` (pp. 164–165). So each sum is indexed by the regular elliptic
conjugacy classes modulo translation by `Z(F) = F^×`. Henniart and Lemaire state the two
formulas in this form (Henniart–Lemaire 2010, 4.3–4.4, printed pp. 72–73). Their sum on `H`
runs over representatives in `H(E)` of the regular elliptic classes of `H(E)` modulo
translation by `Z(F)`. Each term carries the factor `c_γ`, the inverse of the finite number of
elements `z γ`, `z ∈ Z(F)`, that are conjugate to `γ` in `H(E)`. Their sum on `G` runs over
representatives in `H(E)` of the regular elliptic classes of `G(F)` modulo translation by
`Z(F)`, with the factor `c'_γ` defined in the same way by conjugacy in `G(F)`. If the image of
`γ` in `PGL_n` is strongly regular, then `c_γ = c'_γ = 1` (4.4, p. 73). This is the case for every
`γ` whose term is not zero below. Indeed, if `g γ g⁻¹ = z γ` with `z ∈ F^×`, then `g` centralizes
the image of `γ` in `PGL_n(F_{v₁})`. When that image is strongly regular, its centralizer is
connected, so it is the image of the centralizer torus of `γ`. Then `g` centralizes `γ` and
`z = 1`. The same argument in `PGL_{m+1}(E_{w₁})` applies to conjugacy in `H(E)`.

Neither lemma makes an assumption on the behaviour of `u₁` and `u₂` in `E`. The comparison
7.7 (pp. 167–168) assumes that they are inert and unramified. Its proof uses, besides the two
lemmas and Lemma 7.4, only that `f_v` and `φ_v` match at every place `v` in the sense of
7.5–7.6 (pp. 166–167). That assumption serves Theorem 7.9 (p. 172, proved in the Appendix,
pp. 185–192), which constructs matching cusp forms at an inert unramified place from
representations that Henniart and Herb choose, and the selection of a cusp in §8. The
conclusion of 7.7 is `Σ_ρ tr ρ(f) = l · Σ_π tr(π(φ) A_π)`. Here `ρ` runs over the cuspidal
representations of `H(𝔸_E)` on which `Z(𝔸_F)` acts by `χ`, and `π` over those of `G(𝔸_F)` on
which it acts by `χ'` and with `π ⊗ κ ≅ π`.

The derived comparison for the given `T` takes `u₁ = v₀` and `u₂ = v₁`, which may be ramified.
It takes for `χ` the restriction to `Z(𝔸_F) = 𝔸_F^×` of the central character `ω_T` of `T`. By
hypothesis 1, `χ` is unitary, and it is trivial on `F^×` because `ω_T` is trivial on `E^×`.
Since `σ` fixes `𝔸_F^×`, the conjugates of `T` have the same restriction, so `T` and its
conjugates occur among the `ρ`. Since `l` is prime and `v₀`, `v₁` do not split,
`E_{w₀}/F_{v₀}` and `E_{w₁}/F_{v₁}` are cyclic extensions of local fields of degree `l`. This is
the setting of §3 of Henniart–Herb, whose local results used below hold for every cyclic
extension. At such a place `Z(F_v) = F_v^×` lies in the centre `E_w^×` of `H_v = GL_{m+1}(E_w)`,
with compact quotient.

The Library's simple trace formulas `Langlands.TraceFormula.generalLinearSimpleTraceFormula` and
`Langlands.TraceFormula.generalLinearSimpleWeightedTraceFormula` are not Lemmas 7.2 and 7.3. They
are stated for convolutions of two compactly supported functions, without a central character,
with traces on the quotients by the rational points and the positive split centre. A proof
through them needs, in addition, a comparison of the operators, orbital integrals and measures
of the two settings. The paired page of the weighted formula leaves that comparison open.

**Compact functions and their averages.** Let `φ_v` be smooth with compact support on `G_v`.
Its average `φ_v^{χ'}(x) = ∫_{Z(F_v)} χ'_v(z) φ_v(z x) dz` lies in `C_c^∞(G_v, χ'_v)`; the
average `f_v^χ` of a function on `H_v` is defined in the same way with `χ_v`. If `φ_v` and `f_v`
match, so do their averages (7.6, pp. 166–167). If `Z(F_v)` acts on `π_v` by `χ'_v`, the
substitution `x ↦ z x` gives `π_v(φ_v^{χ'}) = ∫_{G_v} φ_v(x) π_v(x) dx`, so averaging changes
neither the traces nor the twisted traces. The same holds on `H_v`. In items 3, 4 and 5 below
the functions are first chosen with compact support and then averaged. The functions of items
1 and 2 are chosen directly in `C_c^∞(G_v, χ'_v)` and `C_c^∞(H_v, χ_v)`.

### The test functions

The pair at each place must match and give the component of `T` a nonzero trace. Unlike in
§8 of Henniart–Herb, the cusp is given and nothing is selected.

1. **At `v₀`: matrix coefficients compact modulo `F_{v₀}^×`.** This is step K5 of the note.
   Write `τ₀ = T_{w₀}` and `σ` again for the automorphism `σ_{w₀}` of `E_{w₀}`. Then `τ₀` is
   supercuspidal and `Z(F_{v₀})` acts on it by `χ_{v₀}`. By hypothesis 4 its conjugates
   `τ₀^{σ^i} = τ₀ ∘ σ^i`, `0 ≤ i < l`, are pairwise non-isomorphic. They are supercuspidal,
   and `Z(F_{v₀})` acts on each by `χ_{v₀}`. The trivial stabilizer makes the `κ`-lift `π₀`
   of `τ₀` supercuspidal (Henniart–Herb, Proposition 5.5, p. 152, with Theorem 8.1 (A),
   p. 173). Its central character is `χ'_{v₀}` (Proposition 4.5 (a), p. 149). Let `A` be the
   unitary operator with `A ∘ κ(det g) π₀(g) = π₀(g) ∘ A`. Let `u` and `u_i` be unit vectors,
   and let `d` and `d_i` be the formal degrees of `π₀` and `τ₀^{σ^i}` for the measures `dg/dz`
   and `dh/dz` modulo `Z(F_{v₀})`. Put
   `φ_{v₀}(g) = d · conj⟨π₀(g) A u, u⟩` and `f_{v₀}(h) = c̄ · Σ_{0 ≤ i < l} d_i · conj⟨τ₀^{σ^i}(h) u_i, u_i⟩`,
   where `c ≠ 0` is the constant of the character identity used below. Both are linear
   combinations of matrix coefficients of supercuspidal representations. They are compactly
   supported modulo `Z(F_{v₀})`; on `H` this holds because `E_{w₀}^×/F_{v₀}^×` is compact.
   They transform under `Z(F_{v₀})` by `χ'_{v₀}⁻¹` and `χ_{v₀}⁻¹`, the central characters
   being unitary. So `φ_{v₀} ∈ C_c^∞(G_{v₀}, χ'_{v₀})` and `f_{v₀} ∈ C_c^∞(H_{v₀}, χ_{v₀})`,
   and they satisfy (iv) of 7.3 and 7.2. No cut-off and no averaging is involved. The two
   functions match in the sense of 7.5–7.6:
   - at the elements of `H` that are regular in `G` and not elliptic, both orbital integrals
     vanish, because the functions are coefficients of supercuspidal representations; such an
     element is elliptic in `H` exactly when it is elliptic in `G` (3.10, p. 144);
   - at an elliptic `γ`, the orbital integrals over `Z(F_{v₀})\G` and `Z(F_{v₀})\H` are
     `conj Θ^A_{π₀}(γ)` and `c̄ · Σ_i conj Θ_{τ₀}(σ^i γ)`. On `H` this is the elliptic
     coefficient formula of Deligne, Kazhdan and Vignéras. On `G` it is the same formula with
     the weight `κ ∘ det` and the operator `A`, proved by their argument (note, K5, item 4);
   - the character identity on the elliptic set (3.11, Remark 2, p. 145, with Lemma 4.3,
     pp. 148–149) is `|D_G(γ)|^{1/2} Θ^A_{π₀}(γ) = c · Δ²(γ) |D_H(γ)|^{1/2} Σ_i Θ_{τ₀}(σ^i γ)`;
     its complex conjugate, with `|Δ²| = 1`, relates the two orbital integrals by the transfer
     factor `Δ = Δ¹ Δ²`;
   - the centralizer `T_γ` of `γ` is the same torus in `G` and in `H`, and `T_γ/Z(F_{v₀})` is
     compact. Dividing by `vol(Z(F_{v₀})\T_γ)` converts these orbital integrals into those
     over `T_γ\G` and `T_γ\H` of 7.5, so `Δ(γ) Λ^G_κ(φ_{v₀}, γ) = Λ^H(f_{v₀}, γ)`.

   By Schur's orthogonality relations, `tr(π₀(φ_{v₀}) ∘ A) = 1`. Each summand of `f_{v₀}` has
   trace one on its own conjugate and trace zero on the others, which are not isomorphic to
   it. So `tr τ₀^{σ^j}(f_{v₀}) = c̄ ≠ 0` for every `j`. This pair is not the pair of
   Theorem 7.9: it serves a given component, at a place that may be ramified.
2. **At `v₁`: strongly regular elliptic support.** Let `Θ` be the character of the
   supercuspidal component `ϱ = T_{w₁}`, and write `σ` for `σ_{w₁}`. The conjugate `ϱ ∘ σ^i`
   has the character `γ ↦ Θ(σ^i γ)`. The function `Σ_i Θ(σ^i γ)` does not vanish identically
   on the regular elliptic set. Its pairing with `Θ` over the elliptic tori modulo `Z(F_{v₁})`
   is, by Schur's relations, the number of `i` with `ϱ ∘ σ^i ≅ ϱ`, which is at least `1` (note,
   K6, item 2). The elements of `H` that are elliptic and regular in `G` with strongly regular
   image in `PGL_n(F_{v₁})` form a dense open subset of the regular elliptic set. So the sum is
   nonzero at some such `δ`. Let `N` be a small compact open neighbourhood of `δ` in `G` and
   `φ_{v₁}` the average `(1_N)^{χ'}` of its characteristic function. Then `φ_{v₁}` lies in
   `C_c^∞(G_{v₁}, χ'_{v₁})` and is supported on regular elliptic elements with strongly
   regular image in `PGL_n(F_{v₁})`. This is (v) of 7.3. By the technique of Theorem 3.8 (i),
   it has a matching `f_{v₁} ∈ C_c^∞(H_{v₁}, χ_{v₁})`, supported on regular elliptic elements of
   `H` that are regular in `G` and have strongly regular image in `PGL_{m+1}(E_{w₁})` (7.7,
   pp. 168–169). This is (v) of 7.2.

   The orbital integrals of `φ_{v₁}` and `f_{v₁}` transform under `Z(F_{v₁})` by `χ'_{v₁}⁻¹`
   and `χ_{v₁}⁻¹`, and those of `f_{v₁}` are invariant under the Galois group (4.4, Remark 2,
   p. 149). For `N` small, they vanish at the regular elements of `H` outside the classes of
   the elements `z γ` with `z ∈ Z(F_{v₁})` and `γ` near one of the `σ^i δ`. Near `δ` they are
   nonzero with constant phase, since `κ ∘ det` is trivial on the centralizers there and near
   `1`, and the factor `Δ²` is locally constant. The character `Θ` transforms by `χ_{v₁}` under
   `Z(F_{v₁})`, so `Θ(t) Λ^H(f_{v₁}, t)` is invariant under `Z(F_{v₁})`. As `f_{v₁}` vanishes off
   the elliptic set, the Weyl integration formula on `Z(F_{v₁})\H` writes `tr ϱ(f_{v₁})` as a
   sum, over the elliptic tori `T` of `H` up to conjugacy, of integrals of
   `|D_H(t)| Θ(t) Λ^H(f_{v₁}, t)` over `Z(F_{v₁})\T`. The integrand is supported in the images in
   these quotients of small neighbourhoods of the conjugates of the `σ^i δ`. For `N` small these
   images are pairwise disjoint. Suppose `σ^i δ` were conjugate in `H` to `z σ^j δ` with
   `z ∈ F_{v₁}^×`. Each `σ^i δ` is conjugate to `δ` in `G`, so `δ` would be conjugate in `G` to
   `z δ`. Then `z = 1`, by the strong regularity of the image of `δ` in `PGL_n(F_{v₁})`, as in
   the paragraph on the index sets. Finally `i = j`: the characteristic polynomials over
   `E_{w₁}` of the `σ^i δ` are the `l` conjugate factors of the characteristic polynomial of `δ`
   over `F_{v₁}`. That polynomial has distinct roots because `δ` is regular in `G`, so the
   factors are pairwise distinct. The character `Θ` is constant near each `σ^i δ`. The
   contributions near the `σ^i δ` have a common nonzero coefficient, by the Galois invariance
   of the orbital integrals and of `|D_H|`. So `tr ϱ(f_{v₁})` is a nonzero multiple of
   `Σ_i Θ(σ^i δ)`.
3. **At the places that split in `E`.** These include the archimedean places: a complex
   place splits, and a real place splits because `E/F` is unramified at the infinite places.
   Here `H_v` is a Levi subgroup of `G_v` and `κ_v = 1`. A compactly supported `φ_v` is
   arbitrary, and `f_v` is the constant term of its average over a maximal compact subgroup
   (7.7, p. 169; 7.8, pp. 171–172). The trace of the component of `T` on `f_v` is the trace
   of an induced representation on `φ_v`, nonzero for suitable `φ_v`. Both are then averaged.
   A real place of `F` that became complex in `E` would need a matching at an archimedean
   place that does not split. Henniart–Herb exclude that case (7.7, p. 169).
4. **Outside a finite set.** `φ_v` runs over the spherical Hecke algebra and `f_v` is its
   image under the map `b_v` of 7.8 (pp. 169–172), which sends the unit to the unit. That they
   match is the fundamental lemma for automorphic induction (7.8). After averaging, the units
   become the functions of (iii) of 7.2 and 7.3.
5. **At the other places that do not split.** At these places `T`, `κ` or `E` is ramified or
   the residue characteristic is small. The component `T_v` is generic and unitary. By the
   classification of generic unitary representations (Henniart–Herb 2.3, Lemma, p. 137,
   after Bernstein), `T_v` is an irreducible induced representation
   `I(η_1 ν^{s_1} × ⋯ × η_r ν^{s_r})` with `η_j` square integrable and `|s_j| < 1/2`. The
   segment of `η_j ν^{s_j}` has real centre `s_j`, and conjugation by `Gal(E_w/F_v)`
   preserves centres. Two linked segments have centres that differ by at least `1`. So no
   segment of `T_v` is linked to a conjugate of another: `T_v` is `Gal(E_w/F_v)`-regular in
   the sense of 2.4 (p. 137). Henniart–Herb, Theorem 5.6 (p. 153), then gives a generic
   `κ`-lift `π_v = I(π_1 × ⋯ × π_r)`, with `π_j` the lift of `η_j ν^{s_j}`. By
   Proposition 4.5 (b) (p. 149), `π_j` is a twist of the lift of the discrete series `η_j`
   (Theorem 8.1 (A), p. 173). Henniart–Lemaire 2010, 2.9 (printed p. 53), draws the same
   conclusion from Tadić's classification. Regularity is a condition on segments. It holds
   even when `T_v` is isomorphic to some of its conjugates, and it is not the condition of
   item 1. By Proposition 4.5 (a), `Z(F_v)` acts on `π_v` by `χ'_v`. Some compactly supported
   `φ_v` with support in the regular set has `tr(π_v(φ_v) ∘ A) ≠ 0`, and Theorem 3.8 (i)
   (p. 142) gives a matching `f_v`. The trace `tr T_v(f_v)` is a nonzero multiple of
   `tr(π_v(φ_v) ∘ A)` by the definition of a lift (Henniart–Lemaire 2010, 2.6, p. 50; the
   same choice is made in 4.10, p. 77). Both are then averaged, which changes neither trace.

### The geometric sides

By items 1 and 2, `f` and `φ` satisfy the hypotheses of Lemmas 7.2 and 7.3 at `u₁ = v₀` and
`u₂ = v₁`, and by items 3 to 5 at every other place. Both sums are indexed by regular elliptic
classes modulo translation by `Z(F) = F^×`, as explained in the paragraph on the index sets.

*The contributing classes.* Let `γ ∈ H(E)` be regular elliptic. If the term of `γ` on the side
of `H` is not zero, then `Λ^H(f_{v₁}, γ) ≠ 0`. By item 2, `f_{v₁}` is supported on elements
regular in `G`, so `γ` is regular in `G`. By the matching at `v₁`,
`Λ^G_κ(φ_{v₁}, γ) ≠ 0`, so `γ` is conjugate in `G_{v₁}` to `z x` with `z ∈ F_{v₁}^×` and `x` in the
support of the function `1_N` of item 2. Hence the image of `γ` in `PGL_n(F_{v₁})` is strongly
regular. If the term of `γ` on the side of `G` is not zero, the same holds by the support of
`φ_{v₁}`. In both cases `c_γ = c'_γ = 1`. Such a `γ` generates over `E` a field `E[γ]` of degree
`m + 1`, so of degree `n` over `F`; it is regular elliptic in `H` and in `G`.

*The count modulo the centre.* Let `γ ∈ H(E)` be regular in `G` with strongly regular image in
`PGL_n(F_{v₁})`. The class of `γ` in `G(F)` meets `H(E)` in the `l` classes of `H(E)` of the
conjugates `σ^a γ`, `0 ≤ a < l` (7.7, pp. 167–168). So the class of `γ` modulo `F^×` in `G(F)`,
the union of the classes of the `z γ` with `z ∈ F^×`, meets `H(E)` in the classes modulo `F^×`
in `H(E)` of the `σ^a γ`. These `l` classes modulo `F^×` are distinct. Suppose that `σ^a γ` and
`z σ^b γ` are conjugate in `H(E)` for some `z ∈ F^×`. The `σ^a γ` are all conjugate to `γ` in
`G(F)`, so `γ` and `z γ` are conjugate in `G(F)`, and `z = 1` by the paragraph on the index sets.
Then `σ^a γ` and `σ^b γ` are conjugate in `H(E)`, and `a = b` by the count of 7.7. So each
contributing class modulo `F^×` on the side of `G` corresponds to exactly `l` contributing
classes modulo `F^×` on the side of `H`, those of the `σ^a γ`.

*The terms.* The product of the local transfer factors is `1` at rational elements (Lemma 7.4,
pp. 165–166). So matching at every place gives `Λ^G_κ(φ, γ) = Λ^H(f, σ^a γ)` for each `a`
(7.7, p. 168). The centralizer of `γ` in `H` over `E` is its centralizer in `G` over `F`, with
the same measures, and the centralizers of the `σ^a γ` are conjugate to it. So the volumes of
Lemmas 7.2 and 7.3 agree. With the factors `c_γ = c'_γ = 1`, the sum of Lemma 7.2 is `l` times the
sum of Lemma 7.3: `tr r_cusp(f) = l · tr(R_cusp(φ) ∘ I_κ)`. Multiplicity one for the cuspidal
spectrum of `H` and of `G` turns this into the identity of 7.7.

### Separation and the conclusion

Vary the spherical functions of item 4. Both sides are absolutely convergent sums of
characters of the spherical Hecke algebras of `G` at the places outside a finite set `S`,
and the standard argument separates them character by character (8.10, p. 177). Consider the
character of `T`, read through the maps `b_v`. On the side of `H`, the cuspidal `ρ` with this
character are the conjugates of `T`. This is the argument of Lemma 8.11 with Lemma 8.13
(pp. 177–179). For each `v ∉ S`, the product over the Galois group of the local
Rankin–Selberg factors of `ρ_v` against the conjugates of `T_v^∨` depends only on the
character. So the corresponding products of partial `L`-functions of `ρ` and of `T` agree.
The product for `T` has a pole at `s = 1`, by the results of Jacquet and Shalika used there.
Hence `ρ` is isomorphic to a conjugate of `T`. The conjugates are pairwise non-isomorphic by
hypothesis 4. Each of them contributes `∏_v tr T_v(f_v)`:

- at `v₀` by item 1;
- at `v₁` and at the places of item 5 because the orbital integrals of `f_v` are invariant
  under the Galois group (4.4, Remark 2, p. 149);
- at the split places because conjugation permutes the factors of the Levi subgroup, which
  does not change the character of the induced representation;
- outside `S` because `b_v` is invariant under the Galois group.

This contribution is not zero by items 1, 2, 3 and 5. So the side of `G` is not zero for this
character. There is a cuspidal `π` of `GL_n(𝔸_F)`, on which `Z(𝔸_F)` acts by `χ'`, with
`π ⊗ (κ ∘ det) ≅ π` and whose spherical characters outside `S` are those of `T` read through
`b_v`. The map `b_v` corresponds to the induction of unramified Weil-group representations
from `W_{E_w}` to `W_{F_v}` (proof of Lemma 8.13, pp. 178–179). So at almost all places the
Hecke eigenvalues of `π` are those of the induction of `T`, which gives the relation
`IsoClass.IsWeakInductionOf` of the conclusion.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter III (printed page = PDF page − 14):

- Definition 6.1 and Theorem 6.2, printed p. 215: for `E/F` cyclic, a cuspidal (more
  generally isobaric) representation over `E` has an automorphically induced representation
  over `F`, defined by the Hecke eigenvalues at almost all places;
- Lemma 6.4, printed p. 217: if `π_E` is cuspidal and not isomorphic to its conjugates, the
  induced representation is cuspidal;
- Theorem 4.2(e), printed p. 202, the prime-degree case.

G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)*, Duke Math. J. 78 (1995) (printed page = PDF page + 130):

- 2.3–2.4, p. 137: classification of generic unitary representations, Galois regularity;
- Theorem 3.8, p. 142: matching with regular support;
- 3.10, p. 144, 3.11, Remark 2, p. 145, and Lemma 4.3, pp. 148–149: the elliptic character
  identity;
- 4.4, Remark 2, and Proposition 4.5, p. 149;
- Proposition 5.5, p. 152, Theorem 5.6, p. 153, and Theorem 8.1 (A), p. 173: `κ`-lifts;
- 7.1–7.3, pp. 161–165: the fixed central characters and the two simple trace formulas, whose
  geometric sums run over `Z(F)\G(F)` in the proof of 7.3 (pp. 164–165);
- 7.4–7.6, pp. 165–167: the global transfer factor, matching, and averaging over the centre;
- 7.7, pp. 167–169: the comparison, for two special places assumed inert and unramified;
- 7.8, pp. 169–172: the fundamental lemma and the split places; Theorem 7.9, p. 172;
- 8.10–8.13, pp. 177–179: separation by the Hecke algebras.

G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
angew. Math. 645 (2010) (printed page = PDF page + 40): 2.6, p. 50, and 2.9, p. 53 (the
`κ`-lift of a generic unitary representation); 4.3–4.4, pp. 72–73 (the two simple trace
formulas with fixed central characters, summed over classes modulo translation by `Z(F)`, with
the factors `c_γ` and `c'_γ`, equal to `1` at elements with strongly regular image in
`PGL_n(F)`); 4.10, p. 77 (matching functions with regular support and nonzero trace).

P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations des algèbres centrales simples
`p`-adiques*, in *Représentations des groupes réductifs sur un corps local* (Hermann, 1984),
Introduction §g, formula (a), printed pp. 36–37: the orbital integrals of a coefficient of a
supercuspidal representation at elliptic elements.

The statement is derived: it is the existence clause of Lemma III.6.4, in the Library's
vocabulary of weak induction, for the classes with supercuspidal components at two places
that do not split and regular at the first of them. Arthur and Clozel prove the theorem for
every cuspidal `π_E` by comparing the full discrete parts of the trace formulas. Henniart and
Herb's comparison is printed for inert unramified special places; the hypotheses at two
places that may be ramified are what the derived comparison of the route needs. Neither
source states this restricted form.
