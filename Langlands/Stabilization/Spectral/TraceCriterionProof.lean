import Langlands.Stabilization.Spectral.TraceCriterion
import Langlands.Stabilization.Spectral.FullSeparationProof
import Langlands.Stabilization.Spectral.CharacterSpectrumProof
import Langlands.Stabilization.Spectral.InducedCentreProof

/-! # Separation by singleton selection and untwisted trace estimates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

private theorem sliceInputs : SliceInputs.{u,w,z} where
  induced := inducedSlice
  canonical := canonicalSliceTransfer
  separation := sliceSeparation
  traceClass := sliceTraceClass
  norms := traceNormBounds
  regular := restrictedSlice
  translate := characterTranslate
  level := levelSelectedTranslateEstimate
  identification := properRemainderIdentification
  weights := properCoefficient
  standard := standardAtZero

set_option maxHeartbeats 8200000 in
/-- Obtain counts on the untwisted spaces and transfer them to the normalized
operators. A single label suffices for the slice argument. -/
theorem traceCriterion : TraceCriterionStatement.{u,w,z} := by
  intro F _ _ G _ _ _ A _ _ _ _ _ D B κ R
  obtain ⟨hslice, h, m, n, _⟩ := fullSeparation.{u,w,z} R
  refine ⟨h, m, n, ?_⟩
  intro hc hi
  obtain ⟨R₀⟩ := (nonempty_countedSpectrum_iff_canonicalTraceClass D.hsmooth).mpr hc
  obtain ⟨K, b, X, I, hK, hX⟩ := exists_compact_adaptedFrame D.hG D.hsmooth
  let R₁ := fun l => (hi l).countedSpectrum D.hG (R.source h l).right.norm
    (R.source h l).right.continuous (inducedCentre (R.P l) (R.source h l).right) hX hK
  refine ⟨hslice, ?_⟩
  intro S L V s J f htest P r
  let labels : Set (Label F G D.hsmooth) := {s}
  let j : labels := ⟨s, rfl⟩
  have hd : DistinctLabels labels V := fun i k _ _ => Subsingleton.elim i k
  have hL := L.isRestrictedLevel
  have hcompact := compact_outside L V
  have hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G := by
    obtain ⟨e, he⟩ := R.geometric.1
    intro g hg
    rw [he]
    exact map_mem_canonicalSubgroup e hg
  have hz : ∀ l x y, P.ρP l (B.lift x) y = y := fun l x =>
    (inducedSlice (R.P l)).2 (R.source h l) _ (B.lift_mem x)
      (B.fixed _ (B.lift_mem x) (B.theta_lift hθ x))
  let Q₀ : CountedDiscreteSpectrum D.hsmooth B.action :=
    ((characterSpectrum D.hsmooth _ B.ξ B.continuous_ξ B.normOne).2.2 R₀).choose
  let Q₁ : ∀ l, CountedDiscreteSpectrum D.hsmooth (P.ρP l) := fun l =>
    ((characterSpectrum D.hsmooth _ B.ξ B.continuous_ξ B.normOne).2.2 (R₁ l)).choose
  have rows : HasEllipticSelection R h labels j L.L V := by
    intro U hU
    exact ⟨Q₀.rows B.norm_action B L.L V hd hcompact L.eventual hU,
      fun l => (Q₁ l).rows (P.norm_ρP l) B L.L V hd hcompact L.eventual hU⟩
  have isTest (t : J) : IsAdelicTestFunction F G (f t) := by
    obtain ⟨a, b, ha, hb, he⟩ := htest t
    rw [he]
    exact (restrictedSlice characterTranslate levelSelectedTranslateEstimate S s L.L hL V
      a b ha hb).2.1
  have est (t : J) := trace_estimates_of_countedSpectrum B L.L V hd hcompact L.eventual P
    hθ hz Q₀ Q₁ ⟨f t, isTest t⟩
  obtain ⟨hr, hT, hW, hf, hs, ht, hsep⟩ := properSliceSeparation sliceInputs R h S labels j
    L.L hL V f htest (fun t _ => (est t).1) (fun t _ => (est t).2.1)
  have fibre (t : J) := properFibre (sliceInputs.{u,w,z}) R h S L.L hL V labels j rows
    (htest t) (hf t) (hs t)
  -- The orbit sum is independent of the realizing transfer and standard return maps.
  -- First prove the integral identity for all such maps, then use those of P in hsep.
  refine ⟨hr, hT, hW, hf, hs, ht, fun t i => ((fibre t).1 i).1, ?_, ?_⟩
  · intro t T W ht' hw
    have he := (fibre t).2 T W ht' hw
    exact ⟨he.1, he.2.2 leviWeylCount⟩
  · let W := fun i : R.Pair => (P.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)
    intro t
    have hdt := hsep P.transferOp W hT hW t
    have he := ((fibre t).2 P.transferOp W hT hW).2.2 leviWeylCount
    exact ⟨hdt.1, hdt.2.trans (congrArg (_ + ·) he)⟩

end Langlands.Stabilization.Spectral
