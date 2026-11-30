# Test choice at two split auxiliary places

Module `Langlands.TraceFormula.CyclicScalarSplitPlaceTestChoice`, namespace
`Langlands.TraceFormula`. It proves the lemma `ne_of_uniquePlace_of_isCyclicShiftSplit`, states
`CyclicScalarSplitPlaceTestChoiceStatement.{u, uW}` and proves it as
`cyclicScalarSplitPlaceTestChoice`, at all universe levels `u` (of the number fields) and `uW`
(of the local factors of the spectral presentation). The module imports
`Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonDischarge`, where the predicate
`CyclicScalarPlaceTestChoice` is defined, and declares as private local instances the Borel
structure on the groups `GL_n(R)` and the algebra, finiteness and module-topology instances of
the local algebras `LocalBaseChangeAlgebra K L (.inr p)` over `K_p`, as in that module.

## Context

- `K L : Type u` are number fields, `L` an algebra over `K`; `σ : L ≃ₐ[K] L`; `r` is a natural
  number and `n = r + 1`. Places `p`, `v`, `v₁`, `v₂` are finite places of `K`
  (`Langlands.Global.FinitePlace K`), and `K_p = p.adicCompletion K`.
- `IsCyclicShiftSplit K L K_p σ l` (module `Langlands.TraceFormula.CyclicFieldGlobalizationStatement`)
  says that there is a `K_p`-algebra isomorphism `e : K_p ⊗_K L ≃ K_p^l` (functions `Fin l → K_p`)
  carrying `1 ⊗ σ` to the cyclic shift of coordinates: `L/K` splits completely at `p` and `σ`
  permutes the factors cyclically.
- `FinitePlacesAbove L v` is the type of finite places of `L` above `v`.
  `localPlaceAboveEquiv K L v q hq` (module `Langlands.TraceFormula.WeilSummandLocalFactor`) is,
  when `q` is the only place above `v` (`hq : ∀ q', q' = q`), the `K_v`-algebra isomorphism from
  `K_v ⊗_K L` (`LocalBaseChangeAlgebra K L (.inr v)`) to the completion `L_q`.
- `U` is a cuspidal operator realization of `GL_n` over `L`
  (`Langlands.Automorphic.CuspidalOperatorRealization L r`), the adele quotient of `L` is compact
  (`[CompactSpace (AdeleQuotient L)]`), and `P : CuspidalSpectralPresentation.{u, uW} U` is a
  spectral presentation of `U`, with local components `P.localComponent w` at the finite places
  `w` of `L`.
- `RegularNormConcordantPair σv l μF μE` (module
  `Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionStatement`) is the type of pairs
  `x = (φ, f)` of Schwartz–Bruhat functions, `φ` on `GL_n(E_v)` with `E_v =
  LocalBaseChangeAlgebra K L (.inr v)` and `f` on `GL_n(K_v)`, that are concordant for `σv`, `l`,
  `μF`, `μE` (`AreConcordant`), such that `φ` is `σv`-regularly supported, `f` is regularly
  supported, and the determinant of every point of the support of `f` is a norm from `E_v`. Here
  it is used with `σv = localGalois K L σ (.inr v)`, `μF = finiteIntegralHaar K n v` and
  `μE = finiteWeilProductHaar K L n v`.
- `CyclicScalarPlaceTestChoice K L r σ l v U lowerX upperX` (module
  `Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonDischarge`), for maps `lowerX` and
  `upperX` from a type `X` to the tests on `GL_n(K_v)` and on `GL_n(E_v)`, says: for all
  measures `mF`, `mL` at the infinite places, scalar cuspidal spectra `D`, factored spectra `C`,
  `σ`-fixed twisted summands `Q` and linear maps `Φ` from the space of `U` to the cuspidal
  spectrum of the Weil restriction whose values are Weil forms of the class of `U`
  (`IsWeilFormClass`) and lie in `Q`, there is a finite set `s₁` of finite places such that for
  every finite set `s ⊇ s₁` with `v ∈ s` and all local Haar data `H` whose finite measures are
  `finiteIntegralHaar` and `finiteWeilProductHaar`, there are test pairs `F p`
  (`CyclicFiniteTestPair`) at the places `p ≠ v` of `s` such that every `x : X` is the local pair
  at `v` (lower test `lowerX x`, grouped upper test `upperX x`) of matched finite tests at `s`
  (`CyclicMatchedFiniteTests`) whose local pairs at the other places of `s` are the `F p`, and
  the twisted trace of `Q` at the grouped upper test of `F p` is nonzero at every place `p ≠ v`
  of `s`.

## The lemma

`ne_of_uniquePlace_of_isCyclicShiftSplit K L σ hl v v' q hq hs`: if `2 ≤ l`, `q` is the only
place of `L` above `v` (`hq : ∀ q', q' = q`) and `IsCyclicShiftSplit K L K_{v'} σ l` holds,
then `v' ≠ v`.

Proof as implemented: if `v' = v`, the inverse of the splitting `e` followed by
`localPlaceAboveEquiv K L v q hq` is a ring isomorphism `f` from `K_v^l` to the field `L_q`. For
`l ≥ 2` the coordinate idempotents `Pi.single 0 1` and `Pi.single 1 1` have product zero, so one
of their images under `f` is zero; since `f` is injective, that idempotent is zero, which is
false at its own coordinate.

## Statement

`CyclicScalarSplitPlaceTestChoiceStatement K L r σ l v U P` is the implication: if

1. `SplitTensorTwistedTraceStatement.{u, u}` (module
   `Langlands.BaseChange.SplitTensorTwistedTraceStatement`): at a split cyclic place, where the
   algebra is a product `F^{m+1}` of copies of the local field `F`, with product Haar measures,
   the twisted trace of the tensor power of an admissible representation at a pure tensor test is
   the ordinary trace at the ordered convolution of the factors;
2. `TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}` (module
   `Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingStatement`): for a cyclic field
   extension `E` of a nonarchimedean local field of characteristic zero, every irreducible
   supercuspidal representation of `GL_n(E)` with an isomorphism `A` onto its `σ`-conjugate has
   nonzero twisted trace `tr(τ(φ) ∘ A)` at some `σ`-elliptically supported test `φ`;
3. `TwistedTraceRegularNonvanishingStatement.{u, u, u}` (module
   `Langlands.BaseChange.TwistedTraceRegularNonvanishingStatement`): the same for irreducible
   admissible representations of `GL_n(E)`, `E` a cyclic algebra, and `σ`-regularly supported
   tests;
4. `IsCyclicAlgebra σ l` and `2 ≤ l`;
5. the isomorphism class of `U` is `σ`-stable (`U.isoClass.IsGaloisStable σ`);
6. `q : FinitePlacesAbove L v` is the only place of `L` above `v`;
7. `v₁ ≠ v₂` are finite places of `K` with `IsCyclicShiftSplit K L K_{v₁} σ l` and
   `IsCyclicShiftSplit K L K_{v₂} σ l`;
8. the local components `P.localComponent w` at all places `w` of `L` above `v₁` and at all
   places above `v₂` are supercuspidal,

then `CyclicScalarPlaceTestChoice K L r σ l v U lowerX upperX` holds for
`X = RegularNormConcordantPair (localGalois K L σ (.inr v)) l (finiteIntegralHaar K n v)
(finiteWeilProductHaar K L n v)`, with `lowerX x = x.val.2` (the test on `GL_n(K_v)`) and
`upperX x = x.val.1` (the test on `GL_n(E_v)`).

The three local statements of items 1–3 are hypotheses: this module does not prove them.

## Proof as implemented

`cyclicScalarSplitPlaceTestChoice`:

- `v₁ ≠ v` and `v₂ ≠ v` by `ne_of_uniquePlace_of_isCyclicShiftSplit`.
- Given `mF`, `mL`, `D`, `C`, `Q`, `Φ` and the two hypotheses on `Φ`, take `s₁ = {v₁, v₂}`.
  For a level `s ⊇ s₁` with `v ∈ s` and normalized local Haar data `H`, the places `v₁`, `v₂`
  lie in `s`.
- `cyclicScalarSplitAuxiliaryTests` (module `Langlands.TraceFormula.CyclicScalarSplitAuxiliaryTests`),
  applied with the places `v`, `v₁`, `v₂` of `s` and the hypotheses above, gives a place `q₁` of
  `L` above `v₁` and test pairs `F p` at the places `p ≠ v` of `s` such that the pair at `v₁` has
  vanishing constant terms (`HasVanishingConstantTerms` for its lower test, and for its upper
  test at `q₁`), the pair at `v₂` is elliptically supported (`IsEllipticSupported` for its lower
  test, `IsSigmaEllipticSupported` for its grouped upper test), and the twisted trace of `Q` is
  nonzero at the grouped upper test of every `F p`.
- `cyclicScalarAssembly_insert` (module `Langlands.TraceFormula.CyclicScalarAssemblyPremises`),
  with the normalization of `H` at `v` and the unique place `q` above `v`, gives for every
  `x : X` matched finite tests at `s` with lower test `x.val.2` and grouped upper test `x.val.1`
  at `v` and local pairs `F p` elsewhere.

These two results give the two clauses of `CyclicScalarPlaceTestChoice`.

## Origin

Source: Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace
formula* (Annals of Mathematics Studies 120, 1989), Chapter 1, §6.3, printed pp. 54–57 (PDF
pp. 68–71), and conditions (3), (4), (3′), (4′) of Lemmas 2.4 and 2.5, printed pp. 13–14 (PDF
pp. 27–28).

The construction in the book. For the cyclic extension `k'/k` of degree `ℓ`, §6.3 (p. 54) fixes
a place `v₀` at which `k'` is a field (the local extension `E/F`), two places `v₁ ≠ v₂` where
`k'` splits, and an inert place `v₃ ≠ v₀`. In the proof of Lemma 6.5 (p. 55) the test function
`f` on `G(𝔸_k)` is: at `v₀` and at `v₃` a function whose trace is `1` at `π_{v₀}`, respectively
at a Steinberg representation `π_{v₃}`, and `0` at every other tempered representation; at `v₁`
a coefficient of a supercuspidal representation; at `v₂` a function as in Lemma 2.4; and an
unramified function at every other finite place. Lemma 2.4 (p. 13) requires (3) that `f_{v₁}` be
a coefficient of a supercuspidal representation and (4) that `f_{v₂}` be supported on the
regular elliptic elements of `G(F_{v₂})` whose image in `PGL(n, F_{v₂})` is regular; conditions
(3′) and (4′) of Lemma 2.5 (p. 14) are the analogues for the function `φ` on `G(𝔸_{k'})`. In the
proof of Theorem 6.2(b) (pp. 56–57), `φ` is a twisted pseudo-coefficient of `Π₀` at `v₀`, is
constructed at the other places as in the proof of (a), and is unramified above the finite
places outside `{v₀, v₁, v₂, v₃}`. The resulting cuspidal `Π` has a supercuspidal component
above `v₁` and a Steinberg component at `v₃`. The argument after identity (6.5) uses the
component at `v₃` to show that the right side has `ℓ` distinct terms `π ⊗ χ`.

What this module adapts. It treats only the roles of `v₀`, `v₁` and `v₂`:

- The place `v`, with only one place of `L` above it, plays the role of `v₀`, and every
  regularly supported concordant pair at `v` is inserted there. The places `v₁` and `v₂`
  differ from `v` automatically (`ne_of_uniquePlace_of_isCyclicShiftSplit`).
- At `v₁`, where the components of `P` are supercuspidal, the condition used is vanishing
  constant terms (`HasVanishingConstantTerms`) of the lower test and of the upper test at one
  place above `v₁`. It replaces the book's coefficient of a supercuspidal representation.
- At `v₂` the conditions used are the Library predicates `IsEllipticSupported` for the lower
  test and `IsSigmaEllipticSupported` for the grouped upper test (module
  `Langlands.BaseChange.EllipticSupport`). The first says that the test vanishes off the regular
  elliptic elements (`IsRegularElliptic`: separable and irreducible characteristic polynomial).
  The second says that every point of the support is norm-associated with a regular elliptic
  element of `GL_n(K_{v₂})`. Neither predicate includes the regularity of the image in `PGL_n`
  that conditions (4) and (4′) require.
- The twisted traces of `Q` at the tests at `v₁` and `v₂` are nonzero because the components
  of `P` there are supercuspidal, by the local statements of items 1 and 2.
- At the other finite places `p ≠ v, v₁, v₂` of a level `s`, the tests are not unramified
  functions. The imported construction (`cyclicScalarSplitAuxiliaryTests`, through
  `exists_cyclicScalarUpperRegularFiniteTest` and item 3) chooses a concordant pair with a
  regularly supported lower test and a `σ`-regularly supported grouped upper test at which the
  twisted trace of `Q` is nonzero. The level is not fixed: `CyclicScalarPlaceTestChoice`
  quantifies over every finite set `s ⊇ {v₁, v₂}` containing `v`.
- The inert Steinberg place `v₃` has no counterpart: no test is fixed at an inert place, and
  no Steinberg condition is assumed.
