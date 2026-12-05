# The global cuspidal cyclic lift of any degree with the regular σ-lift identity (proof)

Module `Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegree`, namespace
`Langlands.TraceFormula`. The theorem

- `cuspidalCyclicBaseChangeRegularLiftAnyDegree :
  CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement.{u, uV, uW}`

proves the proposition of module
`Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement` at all of its
universe parameters, with no hypotheses.

## The statement

Let `L/K` be a cyclic extension of number fields of degree `l` with generator `σ`, split at every
infinite place with cyclic shift action, and with compact adele quotients. Let `S` be a cuspidal
operator realization of `GL_{r+1}` over `K` with unitary central character and `D` a spectral
presentation of `S` with irreducible admissible components at every finite place, supercuspidal
at two distinct finite places `v₁, v₂` that split with cyclic shift action. Then there are a
cuspidal operator realization `T` of `GL_{r+1}` over `L` and a spectral presentation `P` of `T`
such that

1. `T` has unitary central character;
2. `P.spectralSystem` is an arithmetic weak base change of `D.spectralSystem`;
3. at every finite place `v` outside the exceptional set of `D` all of whose places `w` above
   are unramified, every such `w` is outside the exceptional set of `P` and the Satake
   parameters of `P` at `w` are those of `D` at `v` raised to the residue degree of `w`;
4. for every finite place `v` of `K` that splits in `L` with cyclic shift action
   (`IsCyclicShiftSplit K L (v.adicCompletion K) σ l`) and every place `w` above `v`, the
   component of `P` at `w`, pulled back along `K_v → L_w`, is isomorphic to the component of
   `D` at `v`;
5. at every finite place `v` with a single place `w` above it, put `E_v = K_v ⊗_K L` (with its
   module topology over `K_v`) and `σ_v = id ⊗ σ`. The component `π_v` of `D` at `v` and the
   component `Π_w` of `P` at `w`, transported to `GL_{r+1}(E_v)`, are admissible and satisfy
   `IsRegularSigmaLift` for some σ_v-intertwiner `A` and some constant `c`: `c ≠ 0`, and the
   same `A` and `c` work for all Haar measures `μF` on `GL_{r+1}(K_v)` and `μE` on
   `GL_{r+1}(E_v)`. For these measures, `tr (Π_w(φ) ∘ A) = c · tr π_v(f)` for every pair
   `(φ, f)` of Schwartz–Bruhat functions that are concordant for `μF, μE`, with `φ` supported
   in the σ_v-regular set, `f` supported in the regular semisimple set, and
   `det g ∈ N_{E_v/K_v}(E_vˣ)` whenever `f(g) ≠ 0`;
6. the components of `P` are irreducible admissible at every finite place.

The method is the comparison of trace formulas of Arthur–Clozel 1989, Chapter 1, §6.3 (printed
pp. 54–57), applied to cuspidal representations with two split supercuspidal components. The
local identity at the places with one place above has the regular form of Henniart–Lemaire
2011, II.6.13 (printed pp. 129–130). In its function-field setting, II.6.13 gives the identity
for concordant tests with σ-regular and regular support that are compact modulo the centre and
have prescribed central characters (the test spaces of II.6.2–II.6.6). Sections II.2.6–II.2.7
(printed pp. 66–67) relate that identity to compactly supported tests by central averaging and
compatible quotient traces. Clause 5 uses the compactly supported formulation: `φ` and `f` are
Schwartz–Bruhat functions on the full groups. It also requires the ordinary test `f` to have
norm determinants wherever it is nonzero. This condition belongs to the Library predicate
`IsRegularSigmaLift`; concordance alone only requires the orbital integrals of `f` to vanish at
the regular non-norms.

## The proof

The theorem is a single term:

```
cuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction
  cuspidalCyclicLiftSpectralComparison.{u, uV, uW}
  Langlands.BaseChange.regularNormTraceNonvanishing.{u, u, u}
```

It combines three theorems of the Library.

- `cuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction` (module
  `Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction`) proves
  `CuspidalCyclicLiftSpectralComparisonStatement.{u, uV, uW} →
  Langlands.BaseChange.RegularNormTraceNonvanishingStatement.{u, u, u} →
  CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement.{u, uV, uW}`. Its page describes the
  argument: the list of lifts given by the spectral comparison is not empty because the
  character of the supercuspidal component at `v₁` is not zero; proportional characters give the
  isomorphisms at the places above the finite places that split with cyclic shift action; and at
  a finite place with one place above it, an ordinary test `f` with regular support, vanishing
  orbital integrals at the regular non-norms, norm determinants on its support and nonzero
  trace, together with a σ-regularly supported `φ` concordant with it (regular transfer,
  Henniart–Lemaire 2011, I.2.5), shows that the coefficient of the twisted trace is not zero.
  The constant of `IsRegularSigmaLift` is the quotient of the two coefficients of the
  comparison, and it does not depend on the Haar measures.
- `cuspidalCyclicLiftSpectralComparison` (module
  `Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparison`) proves
  `CuspidalCyclicLiftSpectralComparisonStatement.{u, uV, uW}`: the comparison of the cuspidal
  spectral sides of the twisted and ordinary trace formulas, collapsed to at most one lift, with
  ordinary traces at the finite places that split with cyclic shift action and twisted traces at
  the finite places with one place above.
- `Langlands.BaseChange.regularNormTraceNonvanishing` (module
  `Langlands.BaseChange.RegularNormTraceNonvanishing`) proves
  `RegularNormTraceNonvanishingStatement.{u, v, uV}`; the proof uses it at `{u, u, u}`, the
  universes required by the reduction. It says that the character of an irreducible admissible
  representation of `GL_n(F)`, for `F` nonarchimedean of characteristic zero, is nonzero on a
  regularly supported test with vanishing orbital integrals at the regular non-norms and norm
  determinants on its support (Harish-Chandra 1999, Theorem 16.3; Henniart–Lemaire 2011, II.6.7).

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

A traversal of the constants on which `cuspidalCyclicBaseChangeRegularLiftAnyDegree` depends
(types and values, transitively; 357,495 constants from 16,885 modules) finds no constant whose
name or module mentions `CyclicTransfer`, `CuspidalCyclicBaseChangeLiftAnyDegreeStatement`,
`SigmaLiftExistence`, `SigmaLiftConductor`, `SigmaLiftStructure`, `LocalLanglands` or
`AutomorphicInduction`. The only constants from modules named after self-pairs come from the
global Rankin–Selberg theory (`Langlands.Global.RankinSelberg.SelfPair*` and
`Langlands.Global.Factors.CuspidalSelfPairContinuation*`, the continuation of the global
self-pair `L`-function of a cuspidal representation), not from a local self-pair Euler identity.

The import closure of this module is larger than its constant dependencies: it contains the
statement-only modules `Langlands.Automorphic.Unramified.CyclicTransferStatement`,
`Langlands.Automorphic.Unramified.CyclicTransferInputsTCStatement` and
`Langlands.Automorphic.Unramified.IsobaricCyclicTransferStatement`, which reach it through
`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonProof`. No declaration of these
modules occurs among the constants on which the proof depends.

## References

- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120, Princeton University Press, 1989, Chapter 1, §6.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mémoires de la SMF 124, 2011, I.2.5, II.6.7 and II.6.13.
- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, University
  Lecture Series 16, American Mathematical Society, 1999, Theorem 16.3.
