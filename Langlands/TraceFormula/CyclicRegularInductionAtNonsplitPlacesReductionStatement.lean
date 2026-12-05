import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement
import Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement
import Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement
import Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftStatement
import Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTestStatement

/-!
# Cyclic automorphic induction at two non-split places from four local statements

The simple trace formula comparison of Henniart–Herb, *Automorphic induction for `GL(n)`
(over local non-archimedean fields)* (1995), 7.1–7.7 and 8.10–8.13 (printed pp. 161–169 and
177–179), for a given cuspidal class over `E` with supercuspidal components at two places of
`E` above non-split places `v₀`, `v₁` of `F`, uses four local results that are statements in
the Library:

* `CyclicInductionFundamentalLemmaStatement` (Waldspurger; Henniart–Herb 7.8), at the places
  unramified in `E` outside a finite set;
* `CyclicInductionSupercuspidalCuspFormMatchingStatement`, the matching cusp forms at `v₀`;
* `CyclicInductionGenericUnitaryNonvanishingLiftStatement`, a `κ`-lift of a generic unitary
  component with a regularly supported function of nonzero twisted trace, at the remaining
  non-split places of a finite set;
* `CyclicInductionSupercuspidalEllipticTestStatement`, the elliptic test functions at `v₁`.

The proposition `CyclicRegularInductionAtNonsplitPlacesReductionStatement` states that they
imply `CyclicRegularInductionAtNonsplitPlacesStatement`, at the universes of the local
completions and of the local components. Statement only. See the paired Markdown.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

open Langlands.BaseChange

namespace Langlands.TraceFormula

/-- **The comparison from four local statements.** The fundamental lemma for unramified cyclic
automorphic induction, the matching cusp forms for a supercuspidal representation with
pairwise non-isomorphic conjugates, the nonvanishing `κ`-lift of a generic unitary
representation and the elliptic test functions for a supercuspidal representation, each for
local fields in the universes of the completions of `F` and `E` and representations in the
universe of the local components over `E`, imply cyclic automorphic induction at two non-split
supercuspidal places. -/
def CyclicRegularInductionAtNonsplitPlacesReductionStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{uF, uE} →
    CyclicInductionSupercuspidalCuspFormMatchingStatement.{uF, uE, uE} →
    CyclicInductionGenericUnitaryNonvanishingLiftStatement.{uF, uE, uF, uE} →
    CyclicInductionSupercuspidalEllipticTestStatement.{uF, uE, uE} →
    CyclicRegularInductionAtNonsplitPlacesStatement.{uF, uE, uV, uW}

end Langlands.TraceFormula
