# The stable cuspidal spectral comparison from a choice of auxiliary tests

Module `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonOfSplitTestChoice`,
namespace `Langlands.TraceFormula`.

`CyclicStableCuspidalSpectralComparisonStatement` (module
`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement`) is the Library's local
spectral comparison at a finite place `v` of `F` with one place of `E` above it, for a `σ`-stable
cusp that is supercuspidal above two split places `v₁ ≠ v₂`. It localizes the global identity
(6.5) of Arthur–Clozel, Chapter 1, Section 6.3(b), at `v`: after separation by Hecke eigenvalues
and factorization over the bad places, and before the sum over the representations of the group
over `F` is collapsed with the fibre theorem. Supercuspidality above both split places is a
hypothesis of the Library's statement, not of the source. This module reduces the statement, at
all universe parameters `uF, uE, uV, uW`, to four statements about fields in the universe `uF`:

* the fundamental lemma `FundamentalLemmaStatement.{uF, uF}`;
* the recovery of cuspidal Euler constituents `CuspidalEulerConstituentRecoveryStatement.{uF, uF}`;
* the cyclic cuspidal fibre statement `CyclicCuspidalFiberStatement.{uF, uF, uV, uV}`
  (Arthur–Clozel, Chapter III, Theorem 3.1);
* `CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW}` (module
  `Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoice`). It
  asserts a choice of tests at the places other than `v`, for the regularly supported concordant
  pairs at `v`.

The module does not prove any of the four.

## Definition

`CyclicStableCuspidalSpectralComparisonOfSplitTestChoiceStatement.{uF, uE, uV, uW}` is the
implication

`FundamentalLemmaStatement.{uF, uF}` →
`CuspidalEulerConstituentRecoveryStatement.{uF, uF}` →
`CyclicCuspidalFiberStatement.{uF, uF, uV, uV}` →
`CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW}` →
`CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW}`.

## Result

`cyclicStableCuspidalSpectralComparison_of_splitTestChoice` proves
`CyclicStableCuspidalSpectralComparisonOfSplitTestChoiceStatement.{uF, uE, uV, uW}`.

## Proof

The proof composes five results, from the inside out:

1. `generalLinearBaseChangeGlobalMatching` (module
   `Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingProof`) proves the global
   matching statement `GeneralLinearBaseChangeGlobalMatchingStatement.{uF}`.
2. `cyclicStableCuspidalHeckeExpansionOnSplitCentre_of_testChoice` takes global matching, the
   fundamental lemma, the recovery statement and the test choice. It gives the Hecke-weighted
   expansions on the split centre, `CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement.{uF,
   uV, uW}`.
3. `cyclicStableCuspidalSpectralComparisonOnSplitCentre_of_heckeExpansion` (module
   `Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentre`) takes the fibre
   statement and these expansions. It gives the comparison for upper cusps trivial on the split
   centre, `CyclicStableCuspidalSpectralComparisonOnSplitCentre.{uF, uV, uW}`. Degree one is the
   direct comparison; degree at least two assembles the expansions.
4. `cyclicStableCuspidalSpectralComparison_of_splitCentre` (module
   `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonSplitCentre`) removes the
   split-centre condition by a unitary twist by a power of the norm. It gives
   `CyclicStableCuspidalSpectralComparisonStatement.{uF, uF, uV, uW}`.
5. `cyclicStableCuspidalSpectralComparison_of_sameUniverse` (module
   `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonUniverse`) replaces the
   extension by an isomorphic field in the base universe. It gives the statement at
   `uF, uE, uV, uW`.

## Origin

The target is derived content of the Library. Arthur–Clozel, *Simple Algebras, Base Change, and
the Advanced Theory of the Trace Formula* (1989), Chapter 1, Section 6.3(b) (printed pp. 56–57)
state the global identity (6.5) for a cuspidal representation over the extension constructed
there. The auxiliary factors there are a coefficient of a supercuspidal representation at the
first split place `v₁`, a function supported in the regular elliptic set at the second split place
`v₂` (the simple trace formulas of Lemmas 2.4–2.5, printed pp. 13–15) and a Steinberg factor at an
additional inert place `v₃`. The Library's statement localizes (6.5) at the place `v` before the
fibre sum is collapsed. Its hypotheses involve no inert place with a Steinberg factor; instead
they require the cusp to be supercuspidal above both split places.

This module composes Library reductions; it is not a step of the source. The fibre statement it
assumes is Arthur–Clozel, Chapter III, Theorem 3.1 (printed p. 201), and the fundamental lemma is
their Chapter 1, Theorem 4.5. In the Library's formulation the test choice at the auxiliary places
is one separate hypothesis. The reductions to fields in one universe and to cusps trivial on the
split centre are internal to the Library.
