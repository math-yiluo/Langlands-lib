# The stable cuspidal spectral comparison from three local twisted trace statements

Module `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonOfTwistedTraces`,
namespace `Langlands.TraceFormula`.

The module `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonOfSplitTestChoice`
reduces `CyclicStableCuspidalSpectralComparisonStatement` to four statements. One of them is the
choice of auxiliary tests `CyclicSplitPlaceRegularPairTestChoiceStatement` (module
`Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoice`). This
module derives that test choice from three local statements about twisted traces, all in the
namespace `Langlands.BaseChange`:

* `SplitTensorTwistedTraceStatement` (module `Langlands.BaseChange.SplitTensorTwistedTraceStatement`).
  Let `F` be a nonarchimedean local field, `ρ` an admissible representation of `GL_n(F)`, and
  let Haar measures on `GL_n(F)` and `GL_n(F^{m+1})` be compatible (`IsSplitProductHaar`). On a
  pure tensor test `φ = ψ₀ ⊗ ⋯ ⊗ ψ_m`, the twisted trace of the tensor power representation
  `splitTensorRep ρ` against the cyclic shift `splitTensorShift` equals the character of `ρ` at
  the ordered convolution `convolutionProduct` of the `ψ_i`.
* `TwistedSupercuspidalEllipticNonvanishingStatement` (module
  `Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingStatement`). For an irreducible
  supercuspidal representation `τ` of `GL_n(E)` (`0 < n`) over a cyclic extension `E` of a
  nonarchimedean local field of characteristic zero, every `σ`-intertwiner `A` of `τ` and every
  Haar measure, the twisted trace `tr(τ(φ) ∘ A)` is nonzero at some test `φ` supported in the
  `σ`-elliptic set.
* `TwistedTraceRegularNonvanishingStatement` (module
  `Langlands.BaseChange.TwistedTraceRegularNonvanishingStatement`). The same for irreducible
  admissible `τ` over a cyclic algebra `E`, with a test supported in the `σ`-regular set.

The module then reduces `CyclicStableCuspidalSpectralComparisonStatement` to six statements: the
three local statements above and three of the four inputs of the module
`CyclicStableCuspidalSpectralComparisonOfSplitTestChoice`. The module proves none of the six.

## Results

* `cyclicSplitPlaceRegularPairTestChoice_of_twistedTraces` takes
  `SplitTensorTwistedTraceStatement.{uF, uF}`,
  `TwistedSupercuspidalEllipticNonvanishingStatement.{uF, uF, uF}` and
  `TwistedTraceRegularNonvanishingStatement.{uF, uF, uF}` and proves
  `CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW}`.
* `CyclicStableCuspidalSpectralComparisonOfTwistedTracesStatement.{uF, uE, uV, uW}` is the
  implication

  `FundamentalLemmaStatement.{uF, uF}` →
  `CuspidalEulerConstituentRecoveryStatement.{uF, uF}` →
  `CyclicCuspidalFiberStatement.{uF, uF, uV, uV}` →
  `SplitTensorTwistedTraceStatement.{uF, uF}` →
  `TwistedSupercuspidalEllipticNonvanishingStatement.{uF, uF, uF}` →
  `TwistedTraceRegularNonvanishingStatement.{uF, uF, uF}` →
  `CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW}`.

  All six premises concern fields in the universe `uF`. The conclusion holds at all four
  universe parameters.
* `cyclicStableCuspidalSpectralComparison_of_twistedTraces` proves
  `CyclicStableCuspidalSpectralComparisonOfTwistedTracesStatement.{uF, uE, uV, uW}`.

## Proof

1. `cyclicSplitPlaceRegularPairTestChoice_of_twistedTraces` introduces the data of
   `CyclicSplitPlaceRegularPairTestChoiceStatement`. These are the number fields `F`, `E` in the
   universe `uF` with their instances, `σ`, `l`, `IsCyclicAlgebra σ l`, `2 ≤ l`, the splitting at
   the infinite places, the finite place `v` with the unique place `w` above it, the split places
   `v₁ ≠ v₂`, the realization `T` with presentation `P`, and the hypotheses on `T` and `P`. It
   then applies `cyclicScalarSplitPlaceTestChoice` (module
   `Langlands.TraceFormula.CyclicScalarSplitPlaceTestChoice`) to the three local statements and
   to the hypotheses that theorem uses: `IsCyclicAlgebra σ l`, `2 ≤ l`, the `σ`-stability of the
   class of `T`, the uniqueness of `w`, `v₁ ≠ v₂`, the splitting at `v₁` and `v₂`, and the
   supercuspidality of the components of `P` above `v₁` and `v₂`. That theorem concludes the same
   instance of `CyclicScalarPlaceTestChoice`, for the family `RegularNormConcordantPair` at `v`
   with lower tests the second and upper tests the first components. The splitting at the
   infinite places, the unitary central character and the triviality on the split centre are not
   used.
2. `cyclicStableCuspidalSpectralComparison_of_twistedTraces` applies
   `cyclicStableCuspidalSpectralComparison_of_splitTestChoice` (module
   `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonOfSplitTestChoice`) to the
   fundamental lemma, the recovery statement, the fibre statement and the test choice from
   step 1.

## Origin

The source is Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter 1. Lemmas 2.4 and 2.5 (printed pp. 13–15) give simple trace
formulas with a coefficient of a supercuspidal representation at one split place and a test
supported on regular elliptic elements at a second one. Section 6.3 (printed pp. 54–57) uses
test functions with these factors at two split places `v₁ ≠ v₂`, together with a Steinberg
factor at an auxiliary inert place `v₃`: in part (a) (Lemma 6.5) for the group over the base
field, and in part (b) for a twisted pseudo-coefficient over the extension, where comparing
traces yields the global identity (6.5) (printed p. 57).

This module composes Library reductions; it is not a step of the source. In the Library's
setup the representation is supercuspidal above both split places, as a hypothesis of
`CyclicSplitPlaceRegularPairTestChoiceStatement`, and no inert Steinberg place occurs. The
three local statements are the local inputs that the module
`Langlands.TraceFormula.CyclicScalarSplitPlaceTestChoice` needs at the two split places and at
the remaining places of a level; the paired Markdown of each statement gives its own source.
Separating these local inputs as hypotheses is specific to the Library's formulation.
