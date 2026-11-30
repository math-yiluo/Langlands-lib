import Langlands.TraceFormula.SigmaTwistedTraceGlobalTest
import Langlands.TraceFormula.SigmaTwistedTraceLocalFactors
import Langlands.TraceFormula.WeilTwistedTraceCuspidalExtraction
import Langlands.TraceFormula.SigmaTwistedTraceGlobalizationUniverse

/-! # Proof of the σ-stable twisted trace globalization

See `SigmaTwistedTraceGlobalizationProof.md`.
-/

noncomputable section

universe u uF uE uR uW

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension
open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open Langlands.GroupScheme

namespace Langlands.TraceFormula

attribute [local instance] sigmaGlobalTestBaseAffine sigmaGlobalTestBaseSmooth
  sigmaGlobalTestAlgebra weilLocalTensorTraceLocalSpaceAddCommGroup

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The σ-stable twisted trace globalization when the base field and the extension lie in the
same universe: the local tests at `v`, `v₁`, `v₂`, the four-place global test (with `v₃` as the
isolating place), the extraction of a σ-stable cusp from the nonzero twisted trace, and the
reading of the local twisted traces at `v`, `v₁`, `v₂`. -/
theorem sigmaTwistedTraceGlobalization_sameUniverse :
    SigmaTwistedTraceGlobalizationStatement.{u, u, uR, uW} := by
  classical
  intro K L _ _ _ _ _ _ _ s l hcyc _ v w hw v₁ v₂ v₃ h12 h13 h23 h1 h2 h3 hs₁ hs₂ hs₃ r
    σv μv _ φ V _ _ τ hτ hirr A htr
  have : FiniteDimensional K L := hcyc.1
  have hl : 0 < l := by
    rw [← hcyc.2.1]
    exact Module.finrank_pos
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  -- The global group and its central data.
  have hL : GeneralLinearWeilAdelicLocalizationStatement.{u} := generalLinearWeilAdelicLocalization
  have hPD : ParabolicDynamicStatement.{u} := parabolicDynamic
  have hG : IsConnectedReductive (cyclicWeilGroup K L (r + 1)) :=
    WeilGeneralLinearSplitComponent.isConnectedReductive_weilGroup K L (r + 1)
  have : (Measure.haar : Measure (normOneSubgroup K (cyclicWeilGroup K L (r + 1)))).IsMulRightInvariant :=
    normOneHaarRightInvariant K _ hG.smooth hG.connectedSpace
  have hcent := WeilGeneralLinearSplitComponent.exists_galoisFixed_centralSplitTorus K L (r + 1)
    (Nat.succ_pos r) s
  obtain ⟨T, i, I, _, eT, hi, hfi, hc, hfix⟩ := hcent
  have := hfi
  -- Measurable structures on the local points at `v`, `v₁`, `v₂`.
  let _ : MeasurableSpace (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr v)) := borel _
  have _ : BorelSpace (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr v)) := ⟨rfl⟩
  let _ : MeasurableSpace (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr v₁)) := borel _
  have _ : BorelSpace (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr v₁)) := ⟨rfl⟩
  let _ : MeasurableSpace (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr v₂)) := borel _
  have _ : BorelSpace (PlaceGroupPoints K (cyclicWeilGroup K L (r + 1)) (.inr v₂)) := ⟨rfl⟩
  -- The local tests.
  have hv₀ := exists_uniquePlaceWeilTest K L r v s (m + 1) hcyc w hw μv φ τ hτ hirr A htr
  obtain ⟨F₀, U₀, hU₀, hU₀ne, hU₀nv, hF₀⟩ := hv₀
  have hv₁ := exists_splitPlaceWeilTest K L r v₁ s m hs₁
  obtain ⟨fv₁, F₁, U₁, hdet₁, hU₁, hU₁ne, hU₁nv, hF₁, w₁, hw₁⟩ := hv₁
  have hv₂ := exists_splitPlaceWeilTest K L r v₂ s m hs₂
  obtain ⟨fv₂, F₂, U₂, hdet₂, hU₂, hU₂ne, hU₂nv, hF₂, -⟩ := hv₂
  obtain ⟨e₃, he₃⟩ := hs₃
  let c₃ : LocalBaseChangeAlgebra K L (.inr v₃) ≃ₐ[v₃.adicCompletion K]
      (Fin (m + 1) → v₃.adicCompletion K) := e₃
  have hc₃ : ∀ z, c₃ (localGalois K L s (.inr v₃) z) =
      splitCyclicShift (v₃.adicCompletion K) (m + 1) (c₃ z) := fun z =>
    funext fun j => congrFun (he₃ z) j
  -- The global test and the σ-stable cusp.
  have hglob := exists_sigmaFourPlaceGlobalTest K L r m hL hPD hG T i hi I eT hc s hcyc hfix
    v v₁ v₂ v₃ h1.symm h2.symm h3.symm h12 h13 h23 c₃ hc₃ F₀ F₁ F₂ U₀ U₁ U₂ hU₀ hU₁ hU₂
    hU₀ne hU₁ne hU₂ne hU₀nv hU₁nv hU₂nv w₁ hw₁
  obtain ⟨hΘ, hΘμ, f, hf, hTC, hRS, htrf, ⟨fw₀, hfw₀, hfac₀⟩, ⟨fw₁, hfw₁, hfac₁⟩,
    ⟨fw₂, hfw₂, hfac₂⟩⟩ := hglob
  have hext₀ := weilTwistedTraceCuspidalExtraction.{u, uW} K L s r hPD hG T i hi I eT hc
    Measure.haar hΘ hΘμ f hf hTC hRS
  have hext := hext₀ (by with_reducible_and_instances exact htrf)
  obtain ⟨R, D, hunit, hstab, hirrD, hloc⟩ := hext
  -- The place `v`.
  let _ : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have _ : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  let _ : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
    moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
  have _ : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have _ : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
  have _ := generalLinear_t2Space_of_finite (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
    (r + 1)
  have _ := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
    (v.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
    (v.adicCompletion K ⊗[K] L) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  have hlv := hloc v μv
  obtain ⟨hPv, Av, hAv⟩ := hlv
  have hnev := hAv φ fw₀ hfw₀ (fun g => by rw [hfac₀ g, hF₀])
  have : Subsingleton (FinitePlacesAbove L v) := ⟨fun a b => (hw a).trans (hw b).symm⟩
  have hsub := exists_twistedDistribution_ne_zero_of_subsingleton w (r + 1)
    (fun q : FinitePlacesAbove L v =>
      (Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) q).comp
        (finiteTensorMap v).toRingHom)
    (fun q : FinitePlacesAbove L v => (D.localComponent q.1).representation) σv μv φ hPv Av hnev
  obtain ⟨hP', A', hne'⟩ := hsub
  -- The place `v₁`.
  let _ : ValuativeRel (v₁.adicCompletion K) := (CompletionPadic.topologicalData v₁).valuativeRel
  have _ : IsNonarchimedeanLocalField (v₁.adicCompletion K) :=
    (CompletionPadic.topologicalData v₁).localField
  let _ : TopologicalSpace (v₁.adicCompletion K ⊗[K] L) :=
    moduleTopology (v₁.adicCompletion K) (v₁.adicCompletion K ⊗[K] L)
  have _ : IsModuleTopology (v₁.adicCompletion K) (v₁.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have _ : IsTopologicalRing (v₁.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (v₁.adicCompletion K) _
  have _ := generalLinear_t2Space_of_finite (v₁.adicCompletion K) (v₁.adicCompletion K ⊗[K] L)
    (r + 1)
  have _ := generalLinear_locallyCompactSpace_of_finite (v₁.adicCompletion K)
    (v₁.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_totallyDisconnectedSpace_of_finite (v₁.adicCompletion K)
    (v₁.adicCompletion K ⊗[K] L) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (v₁.adicCompletion K ⊗[K] L)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (v₁.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  have hlv₁ := hloc v₁ Measure.haar
  obtain ⟨hP₁, A₁, hA₁⟩ := hlv₁
  have hne₁ := hA₁ fv₁ fw₁ hfw₁ (fun g => by rw [hfac₁ g, hF₁])
  have hsc₁ := hdet₁ (fun q => D.localComponent q.1) (fun q => hirrD q.1) hP₁ A₁ Measure.haar
    hne₁
  -- The place `v₂`.
  let _ : ValuativeRel (v₂.adicCompletion K) := (CompletionPadic.topologicalData v₂).valuativeRel
  have _ : IsNonarchimedeanLocalField (v₂.adicCompletion K) :=
    (CompletionPadic.topologicalData v₂).localField
  let _ : TopologicalSpace (v₂.adicCompletion K ⊗[K] L) :=
    moduleTopology (v₂.adicCompletion K) (v₂.adicCompletion K ⊗[K] L)
  have _ : IsModuleTopology (v₂.adicCompletion K) (v₂.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have _ : IsTopologicalRing (v₂.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (v₂.adicCompletion K) _
  have _ := generalLinear_t2Space_of_finite (v₂.adicCompletion K) (v₂.adicCompletion K ⊗[K] L)
    (r + 1)
  have _ := generalLinear_locallyCompactSpace_of_finite (v₂.adicCompletion K)
    (v₂.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_totallyDisconnectedSpace_of_finite (v₂.adicCompletion K)
    (v₂.adicCompletion K ⊗[K] L) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (v₂.adicCompletion K ⊗[K] L)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (v₂.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  have hlv₂ := hloc v₂ Measure.haar
  obtain ⟨hP₂, A₂, hA₂⟩ := hlv₂
  have hne₂ := hA₂ fv₂ fw₂ hfw₂ (fun g => by rw [hfac₂ g, hF₂])
  have hsc₂ := hdet₂ (fun q => D.localComponent q.1) (fun q => hirrD q.1) hP₂ A₂ Measure.haar
    hne₂
  -- Conclusion.
  refine ⟨R, D, hunit, hstab, hsc₁, hsc₂, (hirrD w.1).1, (hirrD w.1).2, ?_⟩
  intro PiV
  with_reducible_and_instances exact ⟨hP', A', hne'⟩

/-- Proof of `SigmaTwistedTraceGlobalizationStatement` at all universe parameters: the
same-universe case, transported along an isomorphism of the extension with a field in the
universe of the base field. -/
theorem sigmaTwistedTraceGlobalization :
    SigmaTwistedTraceGlobalizationStatement.{uF, uE, uR, uW} :=
  sigmaTwistedTraceGlobalization_of_sameUniverse.{uF, uE, uR, uW}
    sigmaTwistedTraceGlobalization_sameUniverse.{uF, uR, uW}

end Langlands.TraceFormula
