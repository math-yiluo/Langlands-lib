import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionStatement
import Langlands.TraceFormula.DegreeOneStableCuspidalSpectralComparison

/-! # Stable cuspidal spectral comparison from the Hecke expansions -/

noncomputable section

universe uF uE uV uW

open MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.HarmonicAnalysis
open scoped TensorProduct

namespace Langlands.TraceFormula

/-- The Hecke-weighted expansions in degree at least two and the cyclic
cuspidal fibre theorem imply the stable cuspidal spectral comparison. -/
def CyclicStableCuspidalSpectralComparisonHeckeReductionStatement : Prop :=
  CyclicCuspidalFiberStatement.{uF, uE, uV, uV} →
  CyclicStableCuspidalHeckeExpansionStatement.{uF, uE, uV, uW} →
  CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW}

set_option maxHeartbeats 1600000 in
/-- Apply the degree-one comparison or assemble the Hecke-weighted expansions,
according to the cyclic degree. -/
theorem cyclicStableCuspidalSpectralComparison_of_heckeExpansion :
    CyclicStableCuspidalSpectralComparisonHeckeReductionStatement.{uF, uE, uV, uW} := by
  intro hFiber hExpansion F E _ _ _ _ _ _ _ σ l hσ hinf v w hw v₁ v₂ hv h₁ h₂
    r T P hT hstable hsuper₁ hsuper₂ hIrred hAdmissible
  rcases Nat.lt_or_ge l 2 with hl | hl
  · obtain rfl : l = 1 := by
      have := hσ.pos
      omega
    exact cyclicStableCuspidalSpectralComparisonDegreeOne.{uF, uE, uV, uW}
      F E σ hσ v w r T P hT hIrred hAdmissible
  · have : IsGalois F E := hσ.isGalois
    have hcard : orderOf σ = Nat.card (E ≃ₐ[F] E) := by
      rw [IsGalois.card_aut_eq_finrank, hσ.2.1, hσ.2.2.2.1]
    have : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_orderOf_eq_card σ hcard
    let K := v.adicCompletion F
    let L := K ⊗[F] E
    let _ : ValuativeRel K := (CompletionPadic.topologicalData v).valuativeRel
    have : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData v).localField
    let _ : TopologicalSpace L := moduleTopology K L
    have : IsModuleTopology K L := ⟨rfl⟩
    have : IsTopologicalRing L := IsModuleTopology.isTopologicalRing K _
    have := LocalFieldTopology.generalLinear_t2Space K (r + 1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace K (r + 1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K (r + 1)
    have := generalLinear_t2Space_of_finite K L (r + 1)
    have := generalLinear_locallyCompactSpace_of_finite K L (r + 1)
    have := generalLinear_totallyDisconnectedSpace_of_finite K L (r + 1)
    let _ : MeasurableSpace (GeneralLinear (r + 1) K) := borel _
    have : BorelSpace (GeneralLinear (r + 1) K) := ⟨rfl⟩
    let _ : MeasurableSpace (GeneralLinear (r + 1) L) := borel _
    have : BorelSpace (GeneralLinear (r + 1) L) := ⟨rfl⟩
    unfold CyclicStableCuspidalHeckeExpansionStatement at hExpansion
    with_reducible_and_instances
      have hExp := hExpansion F E σ l hσ hl hinf v w hw v₁ v₂ hv h₁ h₂ r T P hT hstable
        hsuper₁ hsuper₂ hIrred hAdmissible
    obtain ⟨hP, A, μF, hμF, μE, hμE, hData⟩ := hExp
    let σv : L ≃ₐ[K] L := Algebra.TensorProduct.congr AlgEquiv.refl σ
    let X := RegularNormConcordantPair σv l μF μE
    have hTrace := cuspidalHeckeTraceAssembly hFiber F E r T P v μF X _ _ hData
    obtain ⟨k, S, D, hS, hπ, a, hsum⟩ := hTrace
    refine ⟨k, S, D, hS, hπ, hP, A, a, μF, hμF, μE, hμE, ?_⟩
    intro φ f hc hφ hf hdet
    exact hsum (⟨⟨φ, f⟩, hc, hφ, hf, hdet⟩ : X)

end Langlands.TraceFormula
