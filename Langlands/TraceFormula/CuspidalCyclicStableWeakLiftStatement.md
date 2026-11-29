# The σ-stable weak lift of a cuspidal representation with two split supercuspidal places (statement)

Module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftStatement`, namespace
`Langlands.TraceFormula`. It is a statement module and contains no proof. It defines one
proposition, with universe parameters `u uV uW`:

- `CuspidalCyclicStableWeakLiftStatement`.

## Hypotheses

The hypotheses are those of `CuspidalCyclicLiftSpectralComparisonStatement` (module
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement`), binder for binder and in
the same order, with the two additional hypotheses `l ≠ 1` (after `IsCyclicAlgebra σ l`) and
`r ≠ 0` (after `∀ (r : ℕ)`). This restricts the spectral comparison to groups `GL_{r+1}` with
`r ≠ 0` and cyclic extensions of degree `l ≠ 1`. In words:

- `K` and `L` are number fields in `Type u` with `[Algebra K L]`, both adele quotients
  `AdeleQuotient K` and `AdeleQuotient L` are compact, `σ : L ≃ₐ[K] L` generates a cyclic
  extension of degree `l` (`IsCyclicAlgebra σ l`), and `l ≠ 1`;
- every infinite place `u` of `K` splits with cyclic shift action:
  `IsCyclicShiftSplit K L u.Completion σ l`;
- `r ≠ 0`, `S` is a cuspidal operator realization of `GL_{r+1}` over `K` with unitary central
  character, and `D : CuspidalSpectralPresentation.{u, uV} S` has irreducible and admissible
  local components `π_v` at every finite place `v`;
- `v₁ ≠ v₂` are finite places of `K` with `IsCyclicShiftSplit K L (vᵢ.adicCompletion K) σ l`,
  and `π_{v₁}` and `π_{v₂}` are supercuspidal (`LocalRealization.IsSupercuspidal`).

## Conclusion

There are `T : CuspidalOperatorRealization L r` and
`P : CuspidalSpectralPresentation.{u, uW} T` such that:

1. `T` has unitary central character;
2. `P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem`: on a cofinite set of places
   of `K`, the Satake parameters of `P` at the places above are the residue-degree powers of
   those of `D`;
3. for every finite place `v` of `K` with `hv : v ∉ D.spectralSystem.exceptional` at which every
   place `w : FinitePlacesAbove L v` has ramification index one over `𝓞 K`, every such `w` is
   outside `P.spectralSystem.exceptional`, and the Satake parameters of `P` at `w` equal
   `(D.spectralSystem.eigenvalues v hv).power (w.1.asIdeal.inertiaDeg (𝓞 K))`;
4. for every finite place `v` of `K` with `IsCyclicShiftSplit K L (v.adicCompletion K) σ l` and
   every `w : FinitePlacesAbove L v`, there is an equivalence of representations between
   `completionPlaceAboveRepresentation v w (P.localComponent w.1).representation`, the local
   component of `P` at `w` pulled back to `GL_{r+1}(K_v)` along the completed embedding
   `K_v → L_w`, and the local component `π_v` of `D`;
5. every finite local component of `P` is irreducible and admissible;
6. the class of `T` is `σ`-stable: `T.isoClass.IsGaloisStable σ`, that is, the class is its own
   arithmetic transport along `σ` (`Langlands.Automorphic.ArithmeticTransportRelation`);
7. the local components of `P` at all places of `L` above `v₁` and at all places above `v₂` are
   supercuspidal.

Clauses 1–5 are clauses 1, 2, 3, 4 and 6 of `CuspidalCyclicBaseChangeLiftAnyDegreeStatement`
(module `Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement`), in the same
Lean form. Clause 5 of that statement, the local `σ`-lift at the places with one place above, is
not part of this statement. Clause 7 is also a consequence of clause 4 at `v₁` and `v₂`, since
the completed embedding `K_v → L_w` is an isomorphism at a split place. It is stated separately,
in the form in which `CyclicStableCuspidalDescentTraceIdentityStatement` takes it as a
hypothesis.

## Instances

The module declares no instances. It makes the five `AddCommGroup` instances declared in
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement`
(`liftComparisonRationalAddCommGroup`, `liftComparisonContinuousAddCommGroup`,
`liftComparisonSmoothAddCommGroup`, `liftComparisonFormsAddCommGroup` and
`liftComparisonLocalSpaceAddCommGroup`, all `Submodule.addCommGroup _`) local instances with
`attribute [local instance]`, so that its hypotheses are elaborated with the same instance terms
as those of the spectral comparison.

## Use

Together with `CyclicStableCuspidalDescentTraceIdentityStatement` and
`WeakBaseChangeFiberNormTraceStatement`, this statement gives the conclusion of
`CuspidalCyclicLiftSpectralComparisonStatement` under its hypotheses and `r ≠ 0`, `l ≠ 1`, with a
list of one member. At a split place, clause 4 gives the ordinary trace identity with both
constants equal to one. At a place with one place above, the descent identity for `T` gives a
twisted trace identity against the local component of some cuspidal `S'` with `T` as weak base
change, and the fibre trace equality replaces `S'` by `S` on tests with determinants in the norm
group. The hypotheses `r ≠ 0` and `l ≠ 1` single out the case in which the trace formula is
needed. For `r = 0` the lift can be constructed directly as the norm pullback of the central
character, and for `l = 1` as the arithmetic transport along the isomorphism `K ≅ L`.

## Provenance

This is derived content: no source states this proposition in this form.

- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120 (1989), Chapter 1, §6.3, Lemma 6.5 and identities
  (6.2)–(6.3) (printed pp. 54–56). There the comparison is made for one particular global
  representation. A local cyclic extension `E/F` at a place `v₀` and a discrete series
  representation `π₀` of `GL_n(F)` are given. The global cyclic extension `k'/k` is chosen with
  two split places `v₁ ≠ v₂` and an inert place `v₃ ≠ v₀`.
  - Lemma 6.5 (printed p. 54, proof p. 55) constructs, by the simple trace formula, a cuspidal
    `π` with `π_{v₀} ≅ π₀`, a prescribed supercuspidal component at `v₁` and a Steinberg
    component at `v₃`. It is unramified at every finite place outside `{v₀, v₁, v₂, v₃}`. The
    lemma leaves the component at `v₂` unspecified: `v₂` is the place of the elliptic test of
    Lemma 2.4 used in the proof.
  - In the comparison (printed p. 55), the lower test `f` satisfies the conditions of that proof:
    a coefficient of `π_{v₁}` at `v₁`, the test of Lemma 2.4 at `v₂`, the function of the proof
    at `v₃` (trace one on `π_{v₃}` and zero on the other tempered representations) and spherical
    tests at the other finite places outside `{v₀, v₁, v₂, v₃}`. Its factor at `v₀` may vary,
    but `f` must satisfy the vanishing conditions of Chapter 1, Proposition 3.1 (printed p. 20):
    its orbital integrals vanish at the regular elements that are not norms. The upper test `φ`
    is associated to `f`; it satisfies the conditions of Lemma 2.5 and is spherical at the
    finite places above the places outside `{v₀, v₁, v₂, v₃}`.
  - Separation by the components at infinity and the Hecke eigenvalues gives (6.2) (printed
    p. 55). Its twisted side consists of the unique cuspidal representation over `k'` determined
    by the Hecke eigenvalues of `π` composed with the norm maps for the Hecke algebras. Its
    ordinary side consists of the representations satisfying (6.1). By Theorem III.3.1 these are
    twists `π ⊗ χ` by class-field characters. The Steinberg component at the inert place `v₃`
    makes the twists by distinct characters distinct, which normalizes (6.2) to (6.3). The
    section also notes that the local identities are immediate at the split places (printed
    p. 56).
- The proposition adapts this comparison to a supplied cuspidal `S` and to every cyclic degree
  `l ≠ 1`. The adaptation uses supercuspidality only at the two given split places `v₁`, `v₂`.
  The components of `S` at the other places are arbitrary, and may for instance be Steinberg;
  no inert Steinberg place is required. The argument for this adaptation is the trace-formula
  argument in the Markdown of `CuspidalCyclicLiftSpectralComparisonStatement` (section "From the
  trace formula", steps 3–6). A coefficient test at one split place and an elliptic test at the
  other satisfy the conditions (3)–(4) and (3′)–(4′) of Arthur–Clozel Chapter 1, so both sides
  of the comparison involve only cuspidal spectra. After separation by infinite components and
  spherical Hecke eigenvalues, the lower side is the fibre of twists of `S` by characters
  trivial on the idele norms. All of them have the trace of `S` on the chosen tests, so the
  separated lower side is nonzero; this replaces the normalization through the Steinberg place.
  Hence a `σ`-stable cuspidal `Π` with the residue-degree Satake parameters exists (clauses 1, 2
  and 6 here). Putting the coefficient test at `v₁` or at `v₂` identifies the components of `Π`
  above that place with `π_{v₁}` or `π_{v₂}` (clauses 4 and 7 at those places). At the other
  split places the separated identity gives the ordinary trace identity with a nonzero
  constant, and linear independence of the characters of irreducible admissible
  representations gives the isomorphism of clause 4. Repeating the spherical comparison at each
  place outside the exceptional set of `D` above which `L` is unramified gives clause 3. The
  finite components of the cuspidal `Π` are irreducible and admissible (clause 5).
- Arthur–Clozel 1989, Chapter III, Theorems 4.2 (printed p. 202) and 5.1 (printed pp. 212–213)
  assume that `E/F` is cyclic of prime degree `l` and concern representations induced from
  cuspidal (Definition 4.1). Let `η` be the class-field character of `E/F`. Theorem 4.2(a): for
  a cuspidal `π` with `π ≇ π ⊗ η` there is a unique `σ`-stable `Π` that weakly lifts `π`, and
  `Π` is cuspidal. Theorem 4.2(b): if `π ≅ π ⊗ η`, the only lift is induced from a proper
  parabolic subgroup. Theorem 5.1 shows that a weak lift of a representation induced from
  cuspidal is a strong lift; its proof treats both cases, `π ≇ π ⊗ η` and `π ≅ π ⊗ η`, so it
  applies after Theorem 4.2(a) and after Theorem 4.2(b). In prime degree these corroborate the
  existence of the `σ`-stable cuspidal lift (clauses 1, 2 and 6) and its local compatibility at
  the unramified and at the split places (clauses 3, 4 and 7). The hypothesis `π ≇ π ⊗ η` of
  Theorem 4.2(a) holds under the present hypotheses. Indeed, if `π ≅ π ⊗ η`, then by
  Theorem 4.2(b) and Theorem 5.1 the components of the lift above a split place `v` are induced
  from a proper parabolic subgroup and are isomorphic to `π_v`, which is then not
  supercuspidal. These theorems do not cover composite degrees `l`. For those degrees the
  proposition rests on the adapted comparison above.
