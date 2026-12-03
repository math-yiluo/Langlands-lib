# Spherical characters and presentations of the summands in the unit supports

Module `Langlands.TraceFormula.CyclicScalarSummandCharacterData`, namespace
`Langlands.TraceFormula`. It states `CyclicScalarSummandCharacterDataStatement.{u, uV}` and proves
it as `cyclicScalarSummandCharacterData`, at all universe levels `u` (of the number fields) and
`uV` (of the local factors of the presentations). The module declares, as private local
instances, the algebraic, topological and measure-theoretic structures on the groups of points
and the additive groups of the spaces of automorphic functions and local realizations that are
needed to state it; it is written in the notation of
`Langlands.TraceFormula.CyclicScalarSphericalInsertion`.

## Context

The parameters are those of `CyclicScalarFactoredSpectra`: number fields `K L : Type u` with `L`
finite over `K`, a natural number `r` (`n = r + 1`), `σ : L ≃ₐ[K] L`, families of measures `mF a`
on `GL_n(K_a)` for the infinite places `a` of `K` and `mL b` on `GL_n(L_b)` for the infinite
places `b` of `L` (arbitrary measures), fixed scalar cuspidal spectra
`D : CyclicScalarCuspidalSpectra K L r σ` and a supplied structure of factored spectra
`C : CyclicScalarFactoredSpectra K L r σ mF mL D`; moreover proofs `hUF`, `hUE` that the integral
subgroups `UF p = baseSpectralIntegralSubgroup K n p` and `UE p = weilSpectralIntegralSubgroup K L
n p` are compact at every finite place `p` (any proofs: they are propositions), the compactness of
the adele quotient of `K` (`[CompactSpace (AdeleQuotient K)]`), a finite set `s` of finite places
of `K` and a place `v ∈ s`. The statement does not construct `C` and holds for every `C`.

Throughout, `p` is a finite place of `K` and:

- for a fixed upper summand `Q` (an element of `{Q : D.twisted // D.perm Q = Q}`), `DE[Q] p t` is
  the twisted trace `twistedDistribution (μE p) ((C.upper Q).ρ p) _ ((C.twist Q).A p).toLinearMap t`
  of the upper factor of `Q` at `p` against the intertwiner of its twist factor, with
  `μE p = weilSpectralFiniteHaar K L n p`;
- for a lower summand `Q : D.ordinary`, `DF[Q] p t` is the ordinary trace
  `Character.distribution (μF p) ((C.lower Q).ρ p) _ t` of the lower factor of `Q` at `p`, with
  `μF p = baseSpectralFiniteHaar K n p`;
- `1_UE` and `1_UF` are the characteristic functions `TestFunction.characteristic (UE p).isClopen
  (hUE p)` and `TestFunction.characteristic (UF p).isClopen (hUF p)` of the integral subgroups;
- for a family `h q ∈ SphericalHeckeAlgebra (towerPadicField p q) r` of spherical functions on
  `GL_n(L_q)`, one for each place `q` of `L` above `p` (`FinitePlacesAbove L p`), `sph h` is the
  test `weilSpectralFiniteTest K L r p (TestFunction.pullback (finiteTensorGLCoordinates K L p
  n).toHomeomorph (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))`, the
  tensor product of the `h q` pulled back to the points of the Weil restriction at `p`;
- for `x ∈ SphericalHeckeAlgebra (CompletionPadic.padicField p) r`, `sph x` is the test
  `baseSpectralFiniteTest K n p (finiteSphericalTest p r x)`, the spherical function `x` on
  `GL_n(K_p)` pulled back to the points of `GL_n` at `p`;
- `SU = cyclicScalarUpperUnitSupport K L r σ mF mL D C hUE s` is the set of fixed upper summands
  `Q` with `DE[Q] p 1_UE ≠ 0` for every `p ∉ s`, and
  `SF = cyclicScalarLowerUnitSupport K L r σ mF mL D C hUF s` the set of lower summands `Q` with
  `DF[Q] p 1_UF ≠ 0` for every `p ∉ s` (module `Langlands.TraceFormula.CyclicScalarSphericalInsertion`).
  For `i : SU` and `j : SF`, `i.1` and `j.1` are the underlying summands.

## Statement

There exist

- `χU : SU → (p : {p // p ∉ s}) → (q : FinitePlacesAbove L p) →
  SphericalHeckeAlgebra (towerPadicField p q) r →ₐ[ℂ] ℂ`,
- `χF : SF → (p : {p // p ∉ s}) → SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ`,
- `S : SF → CuspidalOperatorRealization K r`,
- `Dp : ∀ j, CuspidalSpectralPresentation.{u, uV} (S j)` and
- `hπ : ∀ j, IsAdmissible ((Dp j).localComponent v).representation`

such that the following two groups of clauses hold.

Characters:

1. for `i : SU`, `p ∉ s` and every family `h`, `DE[i.1] p (sph h) = DE[i.1] p 1_UE * ∏ q, χU i p q (h q)`;
2. for every fixed upper summand `Q` and `p ∉ s` with `DE[Q] p 1_UE = 0`, `DE[Q] p (sph h) = 0`
   for every family `h`;
3. for `j : SF`, `p ∉ s` and every `x`, `DF[j.1] p (sph x) = DF[j.1] p 1_UF * χF j p x`;
4. for every lower summand `Q` and `p ∉ s` with `DF[Q] p 1_UF = 0`, `DF[Q] p (sph x) = 0` for
   every `x`;
5. `‖χU i p q h‖ ≤ ∫ ‖h g‖ d(sphericalHaar (towerPadicField p q) r)(g)` for all `p ∉ s`, `q`, `h`
   and `i`;
6. `‖χF j p h‖ ≤ ∫ ‖h g‖ d(sphericalHaar (CompletionPadic.padicField p) r)(g)` for all `p ∉ s`,
   `h` and `j`;
7. `χU i p q (star h) = starRingEnd ℂ (χU i p q h)` for all `i`, `p ∉ s`, `q` and `h`;
8. `χF j p (star h) = starRingEnd ℂ (χF j p h)` for all `j`, `p ∉ s` and `h`.

Presentations:

9. `j ↦ (S j).isoClass` is injective;
10. for every `j`, `S j` has a unitary central character (`HasUnitaryCentralCharacter`) and the
    local component `(Dp j).localComponent v` is irreducible;
11. for every `j`, for all but finitely many finite places `p` (`∀ᶠ p in Filter.cofinite`) there
    are `hp : p ∉ s` and `hs : p ∉ (Dp j).spectralSystem.exceptional` with
    `IsSatakeCharacter (CompletionPadic.padicField p) r ((Dp j).spectralSystem.eigenvalues p hs)
    (χF j ⟨p, hp⟩)`;
12. for every `j` and every Schwartz–Bruhat function `f` on `GL_n(K_v)`,
    `DF[j.1] v (baseSpectralFiniteTest K n v f) = Character.distribution (finiteIntegralHaar K n v)
    ((Dp j).localComponent v).representation (hπ j) f`, where `finiteIntegralHaar K n v` is the
    Haar measure on `GL_n(K_v)` giving `GL_n(𝒪_v)` mass one.

The characters are given only on the unit supports; the vanishing clauses 2 and 4 hold for every
summand. The presentations are given only for the lower summands of the unit support.

## Sources

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §6.3, printed p. 55 (PDF p. 69): the representations on the two sides of the
comparison are separated by their components at infinity and their Hecke eigenvalues, that is, by
the characters of the spherical Hecke algebras at almost all places through which the unramified
local traces act. Chapter 1, §4.2, printed p. 37 (PDF p. 51), identifies the spherical Hecke
algebra with the symmetric Laurent polynomials on the complex diagonal torus (the Satake
isomorphism), so that the characters of clause 11 are evaluations at the Satake parameters. The
statement is a derived form of these inputs: it collects, on the summands whose unramified traces
do not vanish outside `s`, the characters and the presentations that this separation uses.

## Proof

`cyclicScalarSummandSphericalCharacter` (module
`Langlands.TraceFormula.CyclicScalarSummandSphericalCharacters`) gives, for every fixed upper
summand and every finite place `p`, characters with the ratio formula, the bound and the star
compatibility when `DE[Q] p 1_UE ≠ 0`, and the vanishing of `DE[Q] p (sph h)` when
`DE[Q] p 1_UE = 0`; likewise for the lower summands. For `i : SU` and `p ∉ s` the membership of
`i.1` in `SU` is the nonvanishing hypothesis, and `χU i p` is chosen (`choose`) from the first
branch; `χF j p` is chosen in the same way for `j : SF`. This gives clauses 1, 3 and 5–8; the
second branches give clauses 2 and 4.

`cyclicScalarLowerSummandPresentations` (module
`Langlands.TraceFormula.CyclicScalarLowerSummandPresentations`) gives, for every lower summand
`Q`, a realization `S₀ Q` and a presentation `P₀ Q` with local factors in universe `uV`, with
injective classes, unitary central characters, irreducible admissible local components at every
finite place, the trace identity at every finite place and the Satake clause. The data are
`S j = S₀ j.1`, `Dp j = P₀ j.1` and `hπ j` the admissibility at `v`. Clause 9 follows from the
injectivity of the classes of `S₀` and of the inclusion `SF → D.ordinary`; clauses 10 and 12 are
the corresponding clauses at `v`.

For clause 11, the finite set `s ∪ (P₀ j.1).spectralSystem.exceptional` gives a cofinite set of
places `p` (`Finset.eventually_cofinite_notMem`), outside both `s` and the exceptional set. At such
a `p`, the Satake clause of `cyclicScalarLowerSummandPresentations` applies to `χF j ⟨p, hp⟩`: its
hypotheses are `DF[j.1] p 1_UF ≠ 0`, which is the membership of `j.1` in `SF`, and the ratio
formula of clause 3.

The proof unfolds the character-data statement and supplies the characters,
presentations, and admissibility witness before assembling the conjunctions.
It proves each clause separately from the corresponding character or
presentation hypothesis.
