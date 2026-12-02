# The factored cyclic comparison on the fibre of a lower summand

Module `Langlands.TraceFormula.CyclicScalarLowerFibreComparison`, namespace
`Langlands.TraceFormula`. It states `CyclicScalarLowerFibreComparisonStatement.{u}` and proves
it as `cyclicScalarLowerFibreComparison`. The statement has `FundamentalLemmaStatement.{u, u}`
(module `Langlands.BaseChange.FundamentalLemmaStatement`) as a hypothesis; this module does not
prove it. The module declares, as private local instances, the structures on the groups of
points needed to state it, and is written in the notation of
[`CyclicScalarSphericalInsertion`](CyclicScalarSphericalInsertion.md).

## Setting

The parameters are those of `CyclicScalarSphericalInsertionStatement`: a finite extension
`L/K` of number fields in one universe `u`, `n = r + 1`, `σ : L ≃ₐ[K] L`, families of measures
`mF`, `mL` on `GL_n` of the infinite completions, scalar cuspidal spectra
`D : CyclicScalarCuspidalSpectra K L r σ` with factored spectra
`C : CyclicScalarFactoredSpectra K L r σ mF mL D`, a natural number `l`, a matched pair `A` of
archimedean convolutions with integrability proofs `hbF`, `hbE`, compactness proofs `hUF`,
`hUE` of the integral subgroups, `H : CyclicLocalHaarData K L n`, a finite set `s` of finite
places of `K` and a real number `c`.

`cyclicScalarLowerWeight … s P j` and `cyclicScalarUpperWeight … s P i` are the ordinary and
twisted weights of matched finite tests `P : CyclicMatchedFiniteTests K L r σ l H s` on a lower
summand `j` and on a fixed upper summand `i`. `SF = cyclicScalarLowerUnitSupport … s` and
`SU = cyclicScalarUpperUnitSupport … s` are the lower and fixed upper summands whose local
(twisted) trace of the integral indicator is nonzero at every finite place outside `s`.

## Statement

`CyclicScalarLowerFibreComparisonStatement K L r σ mF mL D C l A hUF hUE hbF hbE H s c`
assumes

1. `FundamentalLemmaStatement.{u, u}`, `IsCyclicAlgebra σ l` and
   `CyclicFiniteHaarNormalization K L r H`;
2. the comparison at every level containing `s`: for every finite `t ⊇ s` and every
   `P : CyclicMatchedFiniteTests K L r σ l H t` the lower weights of `P` have a sum `X`, the
   upper weights a sum `Y`, and `Y = c · X`;
3. homomorphisms `b p q` from the spherical Hecke algebra of `GL_n(L_q)` to that of
   `GL_n(K_p)`, for the places `p ∉ s` and `q` above `p`, each with ramification index one and
   an unramified base change homomorphism of the inertia degree (`IsUnramifiedBaseChangeHom`);
4. characters `χU i p q` of the spherical Hecke algebras of the `L_q`, for `i ∈ SU` and
   `p ∉ s`, and characters `χF j p` of the spherical Hecke algebra of `K_p`, for `j ∈ SF` and
   `p ∉ s`, satisfying the ratio formulas and the two vanishing clauses of
   `CyclicScalarSphericalInsertionStatement` (its premises 4 to 7): the local trace of an
   inserted spherical test is the trace of the integral indicator times the value of the
   character, and a summand whose trace of the integral indicator vanishes at `p` has trace
   zero on every inserted spherical test at `p`;
5. the bounds `‖χU i p q h‖ ≤ ∫ ‖h‖` and `‖χF j p h‖ ≤ ∫ ‖h‖` for the measures `sphericalHaar`,
   and `χU i p q (star h) = conj (χU i p q h)`, `χF j p (star h) = conj (χF j p h)`.

These are the data and properties supplied by `CyclicScalarSummandCharacterDataStatement`
(module [`CyclicScalarSummandCharacterData`](CyclicScalarSummandCharacterData.md)).

The conclusion: for every `P : CyclicMatchedFiniteTests K L r σ l H s` and every `j₀ ∈ SF`,

```text
∑' (i ∈ SU with χU i p q = χF j₀ p ∘ b p q for all p ∉ s and q above p),
    cyclicScalarUpperWeight … s P i
  = c · ∑' (j ∈ SF with χF j p ∘ b p q = χF j₀ p ∘ b p q for all p ∉ s and q above p),
    cyclicScalarLowerWeight … s P j.
```

The left side runs over the fixed upper summands of the unit support whose spherical characters
are those of `j₀` composed with the base change homomorphisms; the right side over the lower
summands of the unit support whose characters, composed with the base change homomorphisms,
agree with those of `j₀`. Since the `b p q` need not be surjective, the lower fibre is defined
through the composed characters.

## Proof

For each matched test family `P'` at level `s`, each finite set `S` of places outside `s` and
each family `h p q` of spherical functions, `cyclicScalarSphericalInsertion` (with premises 1
to 4) gives sums `Y` of `cyclicScalarUpperWeight … s P' i · ∏_{p ∈ S} ∏_q χU i p q (h p q)` over
`SU` and `X` of `cyclicScalarLowerWeight … s P' j · ∏_{p ∈ S} ∏_q χF j p (b p q (h p q))` over
`SF` with `Y = c · X`. These are the expansion hypotheses of
`SphericalLowerFibreComparisonStatement` (module
[`LowerCharacterFibreComparison`](LowerCharacterFibreComparison.md)) with excluded set `s`,
parameter type the matched test families at level `s`, index types `SU` and `SF`, and
coefficients the two weights. Its remaining hypotheses are the unramified base change property
in premise 3 and the bounds and star compatibility of premise 5. `sphericalLowerFibreComparison`
then gives the equality at `P` and `j₀`.

## Origin

In the proof of Theorem 6.2 of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter 1, §6.3 (printed pp. 54–56), the comparison of the
two trace formulas is separated by the components at infinity and the Hecke eigenvalues at the
places outside a finite set. For the base change of a given cuspidal representation `π` over the
base field this gives the identity (6.2) (printed p. 55): its twisted side consists of the
representation whose Hecke eigencharacters are those of `π` composed with the norm maps of Hecke
algebras, and its ordinary side of the representations `π'` satisfying (6.1) (printed p. 54)
at the unramified places `v`: the `f_v`-th powers of their Satake parameters, `f_v` the residue
degree, agree with those of `π`, equivalently their eigencharacters composed with these maps
agree with those of `π`. Compare Henniart–Lemaire, *Changement de base et induction automorphe
pour GL_n en caractéristique non nulle* (Mém. SMF 124, 2011), II.6.10 (printed pp. 125–126).
The statement is internal to the Library's models: it is this separation for the factored
cyclic comparison at a fixed level, with the summands and weights of
`CyclicScalarSphericalInsertion`.
