# The stable cuspidal spectral comparison at a place with one place above: proof

Module `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonProof`, namespace
`Langlands.TraceFormula`. It contains one theorem and no definitions:

```
theorem cyclicStableCuspidalSpectralComparison :
    CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW}
```

The proposition `CyclicStableCuspidalSpectralComparisonStatement` is defined and explained in the
module `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement`
([statement page](CyclicStableCuspidalSpectralComparisonStatement.md)). The theorem proves it with
no added hypothesis and with all four universe parameters free: `uF` and `uE` of the number fields
`F` and `E`, `uV` of the presentations over `F` and `uW` of the presentation of the cusp over `E`.

In words: let `E/F` be a cyclic extension of number fields of degree `l ≥ 1` with generator `σ`,
split completely at the infinite places, let `v` be a finite place of `F` with only one place `w`
of `E` above it, and let `v₁ ≠ v₂` be finite places of `F` that split completely in `E`. Let `Π` be
a cuspidal automorphic representation of `GL_n(𝔸_E)` with unitary central character, isomorphic
to its `σ`-conjugate, supercuspidal at all places above `v₁` and above `v₂`, with irreducible
admissible component `Π_w`. Then there are finitely many cuspidal `π_1, …, π_k` of `GL_n(𝔸_F)`
with unitary central characters, of which `Π` is a weak base change, with irreducible admissible
components `π_{i,v}`, a `σ`-intertwiner `A` of `Π_w`, coefficients `a_i` and Haar measures at `v`
such that `tr (Π_w(φ) ∘ A) = Σ_i a_i · tr π_{i,v}(f)` for all concordant pairs `(φ, f)` at `v`
with `φ` supported in the `σ`-regular set, `f` in the regular semisimple set and `det g` a norm
from `E_v` wherever `f g ≠ 0`.

## Proof

The proof has two steps.

### Step 1: the choice of auxiliary tests at the split places

The proof first establishes `CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW}` (module
`Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoice`). After
introducing its hypotheses (number fields `F`, `E` in the universe `uF`, `σ`, `l` with
`IsCyclicAlgebra σ l` and `2 ≤ l`, the unique place `w` above `v`, the split places `v₁ ≠ v₂`, the
cusp `T` with presentation `P`, the `σ`-stability of its class and the supercuspidality of the
components above `v₁` and `v₂`), it applies `cyclicScalarSplitPlaceTestChoice.{uF, uW}` (module
`Langlands.TraceFormula.CyclicScalarSplitPlaceTestChoice`). That theorem proves
`CyclicScalarSplitPlaceTestChoiceStatement`, whose first three hypotheses are local statements
about twisted traces; they are supplied by the following theorems of the Library:

- `splitTensorTwistedTrace.{uF, uF}` (module `Langlands.BaseChange.SplitTensorTwistedTraceProof`),
  proving `SplitTensorTwistedTraceStatement`: at a split cyclic place, the twisted trace of the
  tensor power of an admissible representation at a pure tensor test is the ordinary trace at the
  ordered convolution of the factors;
- `twistedSupercuspidalEllipticNonvanishing.{uF, uF, uF}` (module
  `Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishing`), proving
  `TwistedSupercuspidalEllipticNonvanishingStatement`: a `σ`-stable irreducible supercuspidal
  representation of `GL_n(E)`, for `E` a cyclic field extension of a nonarchimedean local field of
  characteristic zero, has nonzero twisted trace at some `σ`-elliptically supported test;
- `twistedTraceRegularNonvanishing.{uF, uF, uF}` (module
  `Langlands.BaseChange.TwistedTraceRegularNonvanishing`), proving
  `TwistedTraceRegularNonvanishingStatement`: the same for `σ`-stable irreducible admissible
  representations of `GL_n(E)`, `E` a cyclic algebra, and `σ`-regularly supported tests.

The remaining hypotheses of `CyclicScalarSplitPlaceTestChoiceStatement` are among those
introduced. Its conclusion, `CyclicScalarPlaceTestChoice` at `v` for the regularly supported
concordant pairs at `v` with the normalized finite Haar measures, is the conclusion of
`CyclicSplitPlaceRegularPairTestChoiceStatement`. The hypotheses that the infinite places split
and that the cusp has unitary central character and is trivial on the split centre are not used
in this step.

### Step 2: the reduction

The proof then applies `cyclicStableCuspidalSpectralComparison_of_splitTestChoice.{uF, uE, uV,
uW}` (module `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonOfSplitTestChoice`).
It proves the implication from four statements about fields in the universe `uF` to the target.
They are supplied as follows:

1. `FundamentalLemmaStatement.{uF, uF}` by `fundamentalLemma.{uF, uF}` (module
   `Langlands.BaseChange.FundamentalLemma`): the fundamental lemma for unramified cyclic base
   change of `GL_n`;
2. `CuspidalEulerConstituentRecoveryStatement.{uF, uF}` by the third conjunct of
   `cuspidalSpectralRigidity.{uF, uF}` (module
   `Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof`), whose type
   `CuspidalSpectralRigidityStatement` is the conjunction of power-trace independence,
   power-trace constituent recovery and Euler constituent recovery;
3. `CyclicCuspidalFiberStatement.{uF, uF, uV, uV}` by `cyclicCuspidalFiber.{uF, uF, uV, uV}`
   (module `Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof`): two cuspidal
   representations of `GL_n(𝔸_F)` whose residue-degree powers agree at almost every place differ
   by a twist by an idele class character trivial on the norms from `E`;
4. `CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW}` by Step 1.

The page of `CyclicStableCuspidalSpectralComparisonOfSplitTestChoice` describes the reduction: the
global matching of `GL_n` base change, the Hecke-weighted expansions on the split centre, the
comparison for cusps trivial on the split centre (the degree-one case directly, degree at least
two from the expansions and the fibre theorem), the removal of the split-centre condition by a
unitary twist, and the passage from an extension `E` in the universe `uE` to an isomorphic field
in the universe `uF`.

## What the proof does not use

The constants used by `cyclicStableCuspidalSpectralComparison`, followed transitively through the
values of definitions and the proofs of theorems in the Lean environment of this module, include
none of the following declarations: `CyclicStableCuspidalDescentTraceIdentityStatement` and the
statement of its reduction, `SigmaDiscreteDescentStatement`,
`SigmaDiscreteRegularDescentStatement`, `CuspidalSigmaLiftExistenceStatement`,
`CuspidalSigmaLiftConductorStatement`, `LocalCyclicBaseChangeStatement`, the cyclic stable
descent statements of Arthur–Clozel, Chapter 3 (`CyclicStableDescentStatement`,
`CyclicPrimeStableCuspidalDescentStatement`), or a statement of the local Langlands
correspondence. This was checked by enumerating the used constants of the theorem with Lean and
comparing their names with this list.

Some used constants have similar names but other content:

- local class field theory (existence of norm subgroups, Weil reciprocity) enters through the
  fibre theorem;
- descent results of local harmonic analysis enter: the descent of orbital integrals to blocks
  and of spherical cosets in the proof of the fundamental lemma (modules such as
  `Langlands.BaseChange.FundamentalLemmaSphericalDescentReduction` and
  `Langlands.BaseChange.SphericalCosetDescent`), and the semisimple descent of twisted characters
  (module `Langlands.BaseChange.TwistedCharacter.CyclicSemisimpleDescent`). They are local
  statements about orbital integrals and characters, not the descent of representations of
  Arthur–Clozel, Chapter 3;
- the degree-one case uses the Library's descent along the trivial extension
  (`DegreeOneCuspidalDescentStatement`, module `Langlands.Automorphic.DegreeOneCuspidalDescent`),
  through `Langlands.TraceFormula.DegreeOneStableCuspidalSpectralComparison`, and three
  degree-one lemmas of the namespace
  `Langlands.Automorphic.Unramified.CyclicStableDescentReduction`
  (`eigenvalues_congr_place`, `isWeakBaseChangeOf_arithmeticComap_of_finrank_eq_one`,
  `ramificationIdx_eq_one_of_finrank_eq_one`), not the cyclic stable descent statements;
- the constants of the namespace `Langlands.BaseChange.SigmaLiftCharacterIdentity` that enter are
  lemmas on characteristic polynomial coefficients, on the openness of the `σ`-regular set and
  on character values at regular elements (`ordinary_regular_values`), and
  the module `Langlands.BaseChange.SigmaLiftNormTwist` contributes a lemma on twisted orbital
  integrals multiplied by a character;
- constants of the namespace `Langlands.Correspondence` that enter are local factors, unramified
  and rank-one infrastructure (for example through the poles of Rankin–Selberg pairs used by
  spectral rigidity), not a correspondence statement.

## Origin

The target is derived content of the Library. Arthur–Clozel, *Simple Algebras, Base Change, and
the Advanced Theory of the Trace Formula* (Annals of Mathematics Studies 120, 1989), Chapter 1,
Section 6.3(b) (printed pp. 56–57) state the global identity (6.5),
`ℓ trace(Π(φ) I_σ) = Σ trace π'(f)`, for a cuspidal representation over the extension
constructed there. The auxiliary factors there are a coefficient of a supercuspidal
representation at the first split place `v₁`, a function supported in the regular elliptic set
at the second split place `v₂` (the simple trace formulas of Lemmas 2.4–2.5, printed pp. 13–15)
and a Steinberg factor at an additional inert place `v₃`. The Library's statement localizes (6.5)
at the place `v` before the sum over the `π'` is collapsed with the fibre theorem. Its hypotheses
involve no inert place with a Steinberg factor; instead they require the cusp to be supercuspidal
above both split places.

The fibre theorem is Arthur–Clozel, Chapter III, Theorem 3.1 (printed p. 201); the Library proves
it from the cuspidal spectral rigidity of Jacquet–Shalika. The fundamental lemma is their
Chapter 1, Theorem 4.5. This module only combines the Library results above; it is not a step of
the source.
