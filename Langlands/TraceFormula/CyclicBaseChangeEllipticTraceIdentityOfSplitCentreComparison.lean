import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityOfSphericalComparison
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentitySplitCentre

/-! # The elliptic twisted trace identity from spherical comparisons on the split centre

`CyclicBaseChangeEllipticTraceIdentityStatement` follows from the cyclic cuspidal fibre
statement, elliptic nonvanishing for twisted supercuspidal characters, and a spherical trace
comparison at the base place for every datum of the identity with both fields in one universe
whose realizations are trivial on their positive split centres
(`CyclicBaseChangeSplitCentreComparisonProducerStatement`). See the paired Markdown. -/

noncomputable section

open MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CuspidalPairPoles

namespace Langlands.TraceFormula

universe u uE uV uW uI uJ

/-- For every datum of the elliptic twisted trace identity with both number fields in the
universe `u` and with both cuspidal realizations trivial on their positive split centres, the
spherical trace comparison at the base place `v` for the elliptic norm test pairs holds
(`CyclicBaseChangeSphericalComparisonAt`). -/
def CyclicBaseChangeSplitCentreComparisonProducerStatement : Prop :=
  ∀ (F : Type u) (E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), l.Prime → ∀ hσ : IsCyclicAlgebra σ l,
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w'' : FinitePlacesAbove E v, w'' = w) →
    ∀ (v' : Langlands.Global.FinitePlace F) (w' : FinitePlacesAbove E v'),
      v' ≠ v → (∀ w'' : FinitePlacesAbove E v', w'' = w') →
    ∀ (r : ℕ) (S : CuspidalOperatorRealization F r) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{u, uW} T),
      IsTrivialOnSplitCentre S → IsTrivialOnSplitCentre T →
      (P.localComponent w.1).IsSupercuspidal →
      (P.localComponent w'.1).IsSupercuspidal →
      CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
        T.isoClass S.isoClass →
    ∀ D : CuspidalSpectralPresentation.{u, uV} S,
      (D.localComponent v).IsIrreducible → (D.localComponent v).IsAdmissible →
      CyclicBaseChangeSphericalComparisonAt.{u, uV, uW, uI, uJ} hσ P w

/-- **The elliptic twisted trace identity from spherical comparisons on the split centre.** The
cyclic cuspidal fibre statement, elliptic nonvanishing for twisted supercuspidal characters and
the spherical trace comparisons for all data in one universe with realizations trivial on their
positive split centres give the identity for number fields in independent universes. -/
theorem cyclicBaseChangeEllipticTraceIdentity_of_splitCentreComparison
    (hfib : CyclicCuspidalFiberStatement.{u, u, uV, uV})
    (hNV : TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u})
    (hcomp : CyclicBaseChangeSplitCentreComparisonProducerStatement.{u, uV, uW, uI, uJ}) :
    CyclicBaseChangeEllipticTraceIdentityStatement.{u, uE, uV, uW} := by
  apply cyclicBaseChangeEllipticTraceIdentity_of_sameUniverse
  apply cyclicBaseChangeEllipticTraceIdentity_of_splitCentre
  intro F E _ _ _ _ _ _ _ _ σ l hl hσ v w hw v' w' hv' hw' r S T P hS hT hsc hsc' hbc
    D hirr hadm
  exact CyclicBaseChangeEllipticConclusion.of_sphericalComparison hσ hfib hNV w hw P D hadm hirr
    hsc hbc (hcomp F E σ l hl hσ v w hw v' w' hv' hw' r S T P hS hT hsc hsc' hbc D hirr hadm)

end Langlands.TraceFormula
