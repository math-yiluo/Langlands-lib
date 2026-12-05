# The trace identity at the second non-split place for cyclic automorphic induction

The module `Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement`
states the proposition `CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uE, uV, uW}`.
It is the global step of the comparison of Henniart–Herb (1995), 7.7 and 8.10–8.13, for one
cuspidal class over `E`, read at the second non-split place `v₁`. Given three local statements
of the Library, it says the following. A combination of twisted traces of cuspidal
representations over `F`, all weakly induced from the class, equals a fixed nonzero multiple of
the sum of the traces of the conjugates of an irreducible admissible component of the class at
`w₁`, for every matching pair of test functions at `v₁` supported in the regular elliptic set.
The file states the proposition and does not prove it.

## Notation

- `E/F` is a cyclic extension of number fields of prime degree `l`, with generator `σ`
  (`Langlands.BaseChange.IsCyclicAlgebra σ l`), unramified at the infinite places
  (`IsUnramifiedAtInfinitePlaces F E`). The instances `CompactSpace (AdeleQuotient F)` and
  `CompactSpace (AdeleQuotient E)` are part of the Library's setting for cuspidal operator
  realizations, as in the target statement.
- `v₀ ≠ v₁` are finite places of `F` with exactly one place `w₀`, respectively `w₁`, of `E`
  above them. `F_{v₁} = FiniteCompletion F v₁` and `E_{w₁} = FiniteCompletion E w₁` are the
  completions (module `Langlands.Global.Adelic`), with the valuative relations and local field
  structures of `Langlands.Global.FiniteCompletionLocalField` and the algebra structure of
  `E_{w₁}` over `F_{v₁}` from the scoped instances of
  `Langlands.Global.AdelicFunctoriality.FiniteExtension`.
- `σ₁ = uniquePlaceCompletionAutEquiv w₁ hw₁ σ` is the automorphism of `E_{w₁}` over `F_{v₁}`
  that extends `σ` (module `Langlands.Global.AdelicFunctoriality.UniquePlaceCompletion`). It
  needs `IsGalois F E`, which the statement takes from `IsCyclicAlgebra σ l` through
  `Langlands.BaseChange.IsCyclicAlgebra.isGalois_and_zpowers`.
- `T` is a cuspidal operator realization of `GL_{m+1}` over `E` with unitary central character
  (`HasUnitaryCentralCharacter T`), `P` a spectral presentation of `T` whose component at `w₀`
  is supercuspidal. For `0 < i < l`, the conjugate of the class of `T` by `σ ^ i` has a
  presentation whose component at `w₀` is supercuspidal and not isomorphic to that of `P`.
  These are the hypotheses of `Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement`
  without its hypothesis at `w₁`.
- `r + 1 = (m + 1) l`. `P₁` is a spectral presentation of `T` whose component at `w₁` is
  irreducible (`LocalRealization.IsIrreducible`) and admissible (`LocalRealization.IsAdmissible`),
  and `τ = (P₁.localComponent w₁).representation`, a representation of `GL_{m+1}(E_{w₁})`.
- `ρ : GL_{(m+1)l}(F_{v₁}) → GL_{r+1}(F_{v₁})` is the reindexing isomorphism along
  `finCongr hr`. A cuspidal operator realization `Ξ` of `GL_{r+1}` over `F` with presentation
  `D` has the component `π = (D.localComponent v₁).representation` at `v₁`, and `π ∘ ρ` is
  that component read on `GL_{(m+1)l}(F_{v₁})`, the group of the matching condition.

## Statement

```
CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uE, uV, uW} :=
  CyclicInductionFundamentalLemmaStatement.{uF, uE} →
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{uF, uE, uE} →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{uF, uE, uF, uE} →
  ∀ F E … σ l (prime) (cyclic) v₀ w₀ (unique) v₁ w₁ (v₁ ≠ v₀) (unique) m T P
    (unitary central character) (supercuspidal at w₀) (conjugates distinct at w₀)
    r (r + 1 = (m + 1) l) P₁,
  (component of P₁ at w₁ irreducible) → (component of P₁ at w₁ admissible) →
  ∃ κ b e₀, κ continuous ∧ ker κ = N(E_{w₁}^×) ∧ e₀ ≠ 0 ∧ σ₁ e₀ = (−1)^{(m+1)(l−1)} e₀ ∧
    ∀ μG μH (Haar measures on GL_{(m+1)l}(F_{v₁}) and GL_{m+1}(E_{w₁})),
    ∃ a₀ k Ξ D hD A c, a₀ ≠ 0 ∧
      (∀ i, Ξ i weakly induced from the class of T ∧ A i a κ-intertwiner of π_i ∘ ρ) ∧
      ∀ φ f, (φ g ≠ 0 → g regular elliptic) →
             (f h ≠ 0 → restrictionEmbedding b (m + 1) h regular elliptic) →
             AreKappaMatching b κ σ₁ e₀ μG μH φ f →
             ∀ hτ, ∑ i, c i * tr ((π_i ∘ ρ)(φ) ∘ A i)
                     = a₀ * ∑ j : Fin l, tr (τ ∘ σ₁^j)(f)
```

In words: the three premises are the fundamental lemma
(`Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement`), the matching cusp forms for
a supercuspidal representation with pairwise non-isomorphic conjugates
(`Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement`) and the
nonvanishing `κ`-lift of a generic unitary representation
(`Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftStatement`), at the same
universes as in `Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesReductionStatement`.
Under the hypotheses listed in the notation, there are:

- a continuous character `κ : F_{v₁}^× → S¹` whose kernel is the norm group
  `LocalClassField.normSubgroup F_{v₁} E_{w₁}`,
- an `F_{v₁}`-basis `b` of `E_{w₁}` indexed by `Fin l`, and
- a nonzero `e₀ ∈ E_{w₁}` with `σ₁ e₀ = (−1)^{(m+1)(l−1)} e₀`,

such that for all Haar measures `μG` on `GL_{(m+1)l}(F_{v₁})` and `μH` on `GL_{m+1}(E_{w₁})`
(Borel σ-algebras) there are:

- a nonzero `a₀ ∈ ℂ`,
- finitely many cuspidal operator realizations `Ξ i` (`i : Fin k`) of `GL_{r+1}` over `F`, with
  presentations `D i`, whose classes are weak automorphic inductions of the class of `T`
  (`CuspidalOperatorRealization.IsoClass.IsWeakInductionOf`, module
  `Langlands.Automorphic.Unramified.WeakTransfer`),
- proofs `hD i` that the components `π_i ∘ ρ` are admissible,
- operators `A i` on the spaces of these components that are `κ`-intertwiners
  (`Langlands.BaseChange.IsKappaIntertwiner`: nonzero, and
  `π_i(ρ g) ∘ A i = κ(det g) · A i ∘ π_i(ρ g)`), and
- coefficients `c i ∈ ℂ`,

such that for all Schwartz–Bruhat functions `φ` on `GL_{(m+1)l}(F_{v₁})` and `f` on
`GL_{m+1}(E_{w₁})`, if `φ` vanishes outside the regular elliptic elements (`IsRegularElliptic`,
module `Langlands.JacquetLanglands.RegularElliptic`), `f` vanishes outside the elements `h`
whose image `restrictionEmbedding b (m + 1) h` is regular elliptic, and `φ` and `f` have
matching `κ`-orbital integrals (`Langlands.BaseChange.AreKappaMatching b κ σ₁ e₀ μG μH φ f`,
Henniart–Herb 3.6), then for all proofs `hτ j` that `τ ∘ σ₁^j` is admissible,

`∑_i c i · tr ((π_i ∘ ρ)(φ) ∘ A i) = a₀ · ∑_{j < l} tr (τ ∘ σ₁^j)(f)`.

The left traces are `twistedDistribution μG (π_i ∘ ρ) (hD i) (A i) φ` and the right ones
`Character.distribution μH (τ ∘ σ₁^j) (hτ j) f`, where `τ ∘ σ₁^j` is `τ` composed with the
entrywise action `entrywiseAut (σ₁ ^ j) (m + 1)`.

## Remarks on the formulation

- **The local data at `v₁`.** `κ`, `b` and `e₀` are existential. A proof takes for `κ` the
  component at `v₁` of the character of `𝔸_F^×` attached to `E/F` by class field theory, for
  `b` the image of an `F`-basis of `E` (with `E ⊗_F F_{v₁} ≅ E_{w₁}`, since `w₁` is the only
  place above `v₁`), and for `e₀` the image of the global element `e₀` of Henniart–Herb 7.4
  (printed pp. 165–166), so that the transfer factors at `v₁` are the components of global
  ones.
- **The supports at `v₁`.** Henniart–Herb's trace formulas, Lemmas 7.2 and 7.3 (printed
  pp. 162–164), have fixed central characters, and condition (v) there asks that the functions
  at the second place be supported on regular elliptic elements whose image in the projective
  group is strongly regular; the remark after Lemma 7.2 says that asking strong regularity in
  the projective group rather than in the linear group is convenient but not strictly
  necessary. Their comparison 7.7 (printed pp. 167–168) uses these hypotheses. The present statement is an adaptation and asks less: `φ` vanishes outside the
  regular elliptic elements of `GL_{(m+1)l}(F_{v₁})` and `f` outside the elements `h` with
  `restrictionEmbedding b (m + 1) h` regular elliptic, with no condition on the images in the
  projective groups. It is designed for a proof through the Library's simple trace formulas,
  which have no central character and use the quotient by the positive real points `A⁺` of a
  split central torus. Their geometric sides run over the conjugacy classes in
  `GL_{(m+1)l}(F)` and `GL_{m+1}(E)` themselves, and the count of classes needs no projective
  condition (`Langlands.TraceFormula.GeneralLinearInductionTraceComparisonStatement`, step 2 of
  its proof sketch). Henniart–Lemaire, 4.6 and its Remark (printed p. 74), also drop the
  projective condition in the setting with fixed central characters, by accounting for the
  classes identified by translation by `F^×`. If `restrictionEmbedding b (m + 1) h` is regular
  elliptic, so is `h`: its characteristic polynomial over `F_{v₁}` is the norm of that of `h`
  over `E_{w₁}`, so a factorization or a repeated root of the latter would give one of the
  former.
- **The central character.** The statement assumes only that the central character of `T` is
  unitary. Such a `T` need not occur in the space of the Library's simple trace formula over
  `E`, on which `A⁺` acts trivially: a twist by `‖det‖^{it}` keeps all hypotheses and can make
  the action of `A⁺` nontrivial. The proof sketch below first twists `T` into that space and
  untwists at the end (steps 1 and 6).
- **The sum over the conjugates.** The class of `T` and its conjugates by `σ ^ j` have the same
  Hecke eigenvalues for the induced spherical functions outside a finite set, so they cannot be
  separated from each other by spherical functions. Since `w₁` is the only place above `v₁`,
  the component at `w₁` of the conjugate by `σ ^ j` is `τ` composed with a power of `σ₁`. The
  right side is therefore the sum over the `l` conjugates, and `a₀` is the common value of the
  product of their local traces at the other places.
- **`a₀` and the family do not depend on `(φ, f)`.** The test functions at the places other
  than `v₁` are fixed once and for all; only the pair at `v₁` varies. They do depend on the
  measures `μG`, `μH`, which is why they come after them.
- **The presentation `P₁`.** The definitions of `CuspidalOperatorRealization.FiniteSlice` and
  `CuspidalSpectralPresentation` allow multiplicity in a local factor: a presentation can have
  at `w₁` a factor that is the sum of two copies of the irreducible component, whose trace is
  twice that of the component. The statement therefore asks that the component of `P₁` at `w₁`
  be irreducible and admissible, as it is in the use below. Two presentations of `T` with
  irreducible components at `w₁` have equivalent components
  (`CuspidalSpectralPresentation.nonempty_localComponent_equiv`, module
  `Langlands.Automorphic.AssociatedPresentationComparison`), so the identity does not depend on
  the choice of such a `P₁`. The identity is asserted for all proofs `hτ j` that the
  `τ ∘ σ₁^j` are admissible; it says nothing without such proofs. Here they exist, because
  `τ` is admissible and `τ ∘ σ₁^j` is `τ` composed with a continuous automorphism of
  `GL_{m+1}(E_{w₁})`, and the trace does not depend on the proof.
- **No hypothesis of supercuspidality at `w₁`.** The identity holds whatever the irreducible
  admissible component of `T` at `w₁`. It is used when that component is supercuspidal, which
  gives a pair `(φ, f)` with nonzero right side (see Use).

## Use

With the local statement `Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTestStatement`
the proposition gives `CyclicRegularInductionAtNonsplitPlacesStatement` under the three premises,
that is, `CyclicRegularInductionAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW}`.

Assume the hypotheses of the target, including that the class of `T` has a supercuspidal
component at `w₁`. By `CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff`
there is a presentation `P₁` whose component `τ` at `w₁` is supercuspidal; it is irreducible
and admissible (`LocalRealization.isSupercuspidal_iff_representation`). Put `r = (m + 1) l − 1`,
and take `κ`, `b`, `e₀` from the present statement. `F_{v₁}` has characteristic zero, `E_{w₁}`
is a finite extension of degree `[E : F] = l` (`localDegree_eq_global_of_unique`), and `σ₁`
presents it as a cyclic algebra of degree `l` (`Langlands.BaseChange.isCyclicAlgebra_uniquePlace`).
So the elliptic-test statement applies to `τ` with `d = l` and rank `m + 1`. For any Haar
measures `μG`, `μH` it gives `φ`, `f` and `a ≠ 0` with:

- the required supports: those of the elliptic-test statement are smaller;
- matching `κ`-orbital integrals;
- `tr (τ ∘ σ₁^j)(f) = a` for every `j < l`.

The present statement then gives

`∑_i c i · tr ((π_i ∘ ρ)(φ) ∘ A i) = a₀ · l · a ≠ 0`.

So the index set `Fin k` is not empty, and `Ξ 0` is a cuspidal operator realization of
`GL_{r+1}` over `F` whose class is weakly induced from the class of `T`, which is the conclusion
of the target.

## Why it is true (sketch)

This is the global argument of Henniart–Herb 7.7 and 8.10–8.13 (printed pp. 167–169 and
177–179), carried out with the Library's simple trace formulas on the quotients by `A⁺`. Fix an
`F`-basis of `E`, which defines the rational embedding `GL_{m+1}(E) → GL_{(m+1)l}(F)`
(`restrictionEmbedding`), the global element `e₀` and the character `κ` of `𝔸_F^×` attached
to `E/F`. Take `κ`, `b`, `e₀` at `v₁` as in the first remark; they do not depend on `T`.

1. **Normalization of the positive centre.** By `cuspidalUnitaryNormPowerTwist` (module
   `Langlands.Global.Factors.CuspidalUnitaryNormPowerTwist`) there is a real `t` such that the
   twist of `T` by the unitary character `‖·‖_E^{it} ∘ det`
   (`HeckeCharacter.normPower E (t i)`) is trivial on the split centre `A⁺`
   (`IsTrivialOnSplitCentre`). Since `‖N_{E/F} x‖_F = ‖x‖_E`, this character is
   `χ ∘ N_{E/F}` with `χ = ‖·‖_F^{it}` (`HeckeCharacter.normPower F (t i)`). Write `T'` for the
   twist (`CuspidalOperatorRealization.heckeDeterminantTwist`). It satisfies the hypotheses of
   the statement:
   - its central character is unitary;
   - the twisted presentations (`CuspidalSpectralPresentation.heckeDeterminantTwist`, module
     `Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist`) have as components the twists of
     the old components by the local characters of `χ ∘ N_{E/F} ∘ det`
     (`heckeDeterminantTwistLocalComponentEquiv`);
   - the conjugate of `T'` by `σ ^ i` is the conjugate of `T` twisted by the same
     `σ`-invariant character, so the components at `w₀` remain supercuspidal and pairwise
     non-isomorphic;
   - the component of `T'` at `w₁` is `τ' = τ ⊗ (χ_{v₁} ∘ N ∘ det)`, irreducible and
     admissible, where `χ_{v₁}` is the component of `χ` at `v₁` and `N` the norm of
     `E_{w₁}/F_{v₁}` (`finiteComponent_comp_ideleClassNorm`).

   Steps 2–5 prove the identity for `T'`, which lies in the space `L²(A⁺ H(E) \ H(𝔸_E))` of the
   simple trace formula of `H = GL_{m+1}` over `E`. Step 6 returns to `T`.
2. **Global test functions.** Let `S` be a finite set of places containing the archimedean
   places, `v₀`, `v₁` and the places listed in the page of
   `CyclicRegularInductionAtNonsplitPlacesReductionStatement`, step 1 of its sketch. Choose the
   local pairs as described there:
   - spherical pairs from the fundamental lemma at the non-split places outside `S`;
   - constant terms at the split places;
   - pairs from the nonvanishing `κ`-lift and Henniart–Herb Theorem 3.8 (i)
     (`Langlands.BaseChange.cyclicInductionRegularTransfer`) at the non-split places of `S`
     other than `v₀`, `v₁`;
   - matching cusp forms at `v₀`, for the component of `T'` at `w₀`;
   - the given pair `(φ, f)` at `v₁`.

   The functions at `v₁` vanish outside the regular elliptic set, which is the hypothesis of
   the simple trace formulas at one finite place. Henniart–Herb's product formula for the
   transfer factors (Lemma 7.4) turns the local matchings into the matching of the global
   orbital integrals at rational elements
   (`Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingStatement`). The `κ`-orbital
   integral at a rational element that is not conjugate to an element of `GL_{m+1}(E)`
   vanishes, because `κ ∘ det` is then not trivial on its centralizer (proof of Henniart–Herb's
   Lemma 7.3, printed pp. 164–165).
3. **Comparison of the geometric sides.** At a rational element of `GL_{m+1}(E)` whose image is
   not regular semisimple, the function at `w₁` vanishes on the whole orbit: the image of a
   conjugate at `v₁` is conjugate to the image of the element, so it is not regular elliptic.
   The comparison of the weighted simple trace formula of `G = GL_{(m+1)l}` over `F` with the
   simple trace formula of `H` over `E`
   (`Langlands.TraceFormula.GeneralLinearInductionTraceComparisonStatement`) then gives
   `tr R_H(f_𝔸) = l · c · tr (R_G(φ_𝔸) ∘ M)`, where `R_H` and `R_G` act on the quotients by
   `A⁺`, `M` is multiplication by `κ ∘ det` and `c` is a constant that depends only on the
   measures.
4. **Spectral sides.** The functions at `v₀` have vanishing constant terms, so the global
   functions integrate to zero along the unipotent radicals of the proper rational parabolic
   subgroups. Such operators map `L²` into the cuspidal spectrum, so both traces are sums over
   the cuspidal representations in the quotients by `A⁺`, each with multiplicity one. For right
   translations `R(g) M = κ(det g) · M R(g)`, so `M` maps the `π`-isotypic subspace to the
   `(π ⊗ κ)`-isotypic one, and only the `π` with `π ⊗ κ ≅ π` contribute on the side of `G`.
   On such a `π`, `M` is a global `κ`-intertwiner, which factors as a product of local
   `κ`-intertwiners, the identity on the spherical vectors outside `S`.
5. **Separation.** Varying the spherical functions outside `S` writes both sides as absolutely
   convergent sums of characters of the spherical Hecke algebras outside `S`; their linear
   independence separates the sums by Hecke eigenvalues (Henniart–Herb 8.10, printed p. 177;
   the Satake comparison at split places, 7.8, printed pp. 170–172). On the side of `H` the
   spherical functions are the images of those on `G`, so the separation is by the induced
   unramified parameters. Fix those of `T'`.
   - On the side of `H`, the cuspidal representations with the induced unramified parameters
     of `T'` are its conjugates `T'^{σ^j}`, `j < l`. This is
     `Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement`, Henniart–Herb's
     Lemma 8.11 without a cuspidal representation over `F`. Here it follows from the partial
     Rankin–Selberg `L`-functions over `E`, with `S` the places above the finite set. Let `ρ`
     be such a representation. By the computation of Henniart–Herb's Lemma 8.13 (printed
     p. 179: `Ind a ⊗ (Ind a')^∨ = ⊕_g Ind (a ⊗ (a'^g)^∨)` for unramified parameters), the local
     factors outside `S` of `∏_{j<l} L^S(s, ρ × (T'^{σ^j})^∨)` depend only on the induced
     unramified parameters of `ρ` and `T'`. Hence this product equals
     `∏_{j<l} L^S(s, T' × (T'^{σ^j})^∨)`. The latter has a pole at `s = 1`: the factor `j = 0`
     has a simple pole (Jacquet–Shalika, *On Euler products and the classification of
     automorphic forms II*, Theorem 4.1, which Henniart–Herb cite in their proof of 8.11), and
     the other factors do not vanish on `Re s = 1` (Shahidi;
     `Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingStatement`). So some factor
     `L^S(s, ρ × (T'^{σ^j})^∨)` has a pole at `s = 1`, and then `ρ ≅ T'^{σ^j}` by the same
     theorem of Jacquet–Shalika. For the completed `L`-functions of cuspidal representations
     trivial on `A⁺`, the poles are described by
     `Langlands.Global.Factors.CuspidalPairPoleStatement`. The argument uses no cuspidal
     representation over `F`, so it applies whatever the side of `G` contains. The `T'^{σ^j}`
     are pairwise non-isomorphic, since their components at `w₀` are. At every place other
     than `w₁` they all have the same local trace:
     - at `w₀`, by the common trace in the matching cusp forms statement;
     - at the places of the `κ`-lift, by the Galois invariance of the orbital integrals;
     - at the split places, because the trace of a constant term on a representation of the
       Levi subgroup is the trace of the original function on the parabolically induced
       representation, which does not depend on the order of the blocks;
     - at the unramified places, because the unit of the spherical Hecke algebra has trace `1`
       on every unramified representation.

     The product of these common traces is `a₀`. It is nonzero by the choice of the
     functions at the places of `S`: nonzero common trace at `w₀`, nonzero traces of the
     `κ`-lift pairs, and constant terms at the split places of functions with nonzero trace
     on the induced representations.
   - On the side of `G`, the cuspidal representations with these induced unramified
     parameters are weakly induced from `T'`. By strong multiplicity one (Jacquet–Shalika)
     there is at most one of them; the statement allows any finite family, also an empty
     one, for which the left side is `0`. Their traces at the places other than `v₁`, times
     `l · c`, are the coefficients `c i`.

   Reading the separated identity as a function of the pair at `v₁` gives the statement for
   `T'`, with cuspidal representations `Ξ' i` weakly induced from `T'`, intertwiners `A' i`
   and coefficients `c i`.
6. **Return to `T`.** Put `Ξ i = Ξ' i ⊗ (χ⁻¹ ∘ det)`, with the twisted presentations. By
   `weakInductionNormTwist` (module `Langlands.Automorphic.Unramified.WeakInductionNormTwist`)
   `Ξ i` is weakly induced from the twist of `T'` by `χ⁻¹ ∘ N_{E/F} ∘ det`, whose class is that
   of `T`. The component of `Ξ i` at `v₁` is `π_i = π'_i ⊗ (χ_{v₁}⁻¹ ∘ det)`; the operator
   `A' i`, transported along `heckeDeterminantTwistLocalComponentEquiv`, is still a
   `κ`-intertwiner, since `χ_{v₁}⁻¹(det g)` is a scalar. Given `(φ, f)` as in the statement,
   put `φ' = φ · (χ_{v₁}⁻¹ ∘ det)` and `f' = f · (χ_{v₁}⁻¹ ∘ N ∘ det)`. They have the same
   supports, and they are again `κ`-matching: `det (restrictionEmbedding b (m + 1) h) =
   N(det h)`, the `κ`-orbital integral of `φ'` at `γ` is `χ_{v₁}⁻¹(det γ)` times that of `φ`,
   and the orbital integral of `f'` at `h` is `χ_{v₁}⁻¹(N(det h))` times that of `f`. Since
   `N ∘ σ₁ = N`, `tr (τ' ∘ σ₁^j)(f') = tr (τ ∘ σ₁^j)(f)`, and `tr (π'_i(φ') ∘ A' i) =
   tr (π_i(φ) ∘ A i)`. So the identity for `T'` at `(φ', f')` is the identity for `T` at
   `(φ, f)`, with the same `a₀` and `c i`.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192, file
  `/home/taskhub/central-library/Henniart-Herb--Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)--1995.pdf`
  (printed page = PDF page + 130). 3.6 and Theorem 3.8, printed pp. 140–142; 7.2–7.4, printed
  pp. 162–166; 7.7, printed pp. 167–169; 7.8, printed pp. 169–172; 8.10–8.13, printed
  pp. 177–179.
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84, file
  `/home/taskhub/central-library/Henniart-Lemaire--Formules de caracteres pour l'induction automorphe--2010.pdf`
  (printed page = PDF page + 40), 4.6 and its Remark, printed p. 74 (the comparison and the
  count of classes).

## Derived content

The sources prove the existence of the automorphic induction. They do not isolate the identity
at one place for a fixed cuspidal class as a statement. The present proposition is that
identity, formulated for this Library:

- in the setting of its simple trace formulas, on the quotients by `A⁺`, with the support
  conditions at `v₁` adapted to that setting (second remark);
- for a class with unitary central character, reduced to the quotient by `A⁺` by a twist;
- for a presentation with irreducible admissible component at `w₁`;
- with the component at `v₁` read through the reindexing `ρ`;
- with the local data `κ`, `b`, `e₀` at `v₁` existential.

The use made of it, with the elliptic test functions at `v₁`, is the final step of
Henniart–Herb 8.11–8.12 (printed p. 178).

## Dependencies

`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement`, the modules of the
three premises, `Langlands.BaseChange.KappaLift` (`IsKappaIntertwiner`),
`Langlands.BaseChange.CyclicInductionTransfer` (`restrictionEmbedding`, `AreKappaMatching`),
`Langlands.ClassFieldTheory.Local.Norms` (`LocalClassField.normSubgroup`),
`Langlands.Global.FiniteCompletionLocalField`, `Langlands.JacquetLanglands.RegularElliptic` and
`Langlands.Global.AdelicFunctoriality.UniquePlaceTensor` (`IsCyclicAlgebra.isGalois_and_zpowers`,
and through it `uniquePlaceCompletionAutEquiv`).
