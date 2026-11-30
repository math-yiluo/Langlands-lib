import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonHeckeReduction
import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonSplitCentre

/-!
# Hecke-weighted expansions for cusps trivial on the split centre

`CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement` is
`CyclicStableCuspidalHeckeExpansionStatement` for number fields in a common universe, with the
additional hypothesis that the upper cusp is trivial on its split centre.
`cyclicStableCuspidalSpectralComparisonOnSplitCentre_of_heckeExpansion` proves that it implies,
together with the cyclic cuspidal fibre theorem, the split-centre form
`CyclicStableCuspidalSpectralComparisonOnSplitCentre` of the spectral comparison at a place
with one place above. See the paired Markdown.

The five `AddCommGroup` instances on the form spaces are those of
`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement`, made local here.
-/

noncomputable section

universe u uV uW

set_option autoImplicit false

open IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.HarmonicAnalysis
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

/-- **Hecke-weighted expansions for upper cusps trivial on the split centre.** The statement
`CyclicStableCuspidalHeckeExpansionStatement` for number fields `F`, `E` in a common universe,
with the additional hypothesis that the upper cusp `T` is trivial on its split centre: in
cyclic degree `l ≥ 2`, the twisted trace of the component `PiV` of `P` at the place `w` above
`v`, against some σv-intertwiner, and the trace of the lower local components at `v` satisfy
`HasCuspidalHeckeTraceComparison` on the concordant regularly supported pairs with lower
determinants in the norm group. -/
def CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l → 2 ≤ l →
    (∀ u : NumberField.InfinitePlace F, IsCyclicShiftSplit F E u.Completion σ l) →
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w' : FinitePlacesAbove E v, w' = w) →
    ∀ (v₁ v₂ : Langlands.Global.FinitePlace F), v₁ ≠ v₂ →
      IsCyclicShiftSplit F E (v₁.adicCompletion F) σ l →
      IsCyclicShiftSplit F E (v₂.adicCompletion F) σ l →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{u, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      CuspidalPairPoles.IsTrivialOnSplitCentre T →
      T.isoClass.IsGaloisStable σ →
      (∀ w₁ : FinitePlacesAbove E v₁, (P.localComponent w₁.1).IsSupercuspidal) →
      (∀ w₂ : FinitePlacesAbove E v₂, (P.localComponent w₂.1).IsSupercuspidal) →
      (P.localComponent w.1).IsIrreducible → (P.localComponent w.1).IsAdmissible →
      letI : ValuativeRel (v.adicCompletion F) :=
        (CompletionPadic.topologicalData v).valuativeRel
      haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
        (CompletionPadic.topologicalData v).localField
      letI : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
        moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
      haveI : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
      haveI : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
        IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
      haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (v.adicCompletion F) (r + 1)
      haveI := generalLinear_t2Space_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      let σv : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F]
          (v.adicCompletion F ⊗[F] E) :=
        Algebra.TensorProduct.congr AlgEquiv.refl σ
      let PiV : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))
          (P.localComponent w.1).Space :=
        (P.localComponent w.1).representation.comp
          (Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
              (finiteTensorMap v).toRingHom))
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
      ∃ (hP : Langlands.IsAdmissible PiV) (A : SigmaIntertwiner σv (r + 1) PiV)
        (μF : Measure (GeneralLinear (r + 1) (v.adicCompletion F))) (_ : μF.IsHaarMeasure)
        (μE : Measure (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))) (_ : μE.IsHaarMeasure),
        HasCuspidalHeckeTraceComparison.{u, u, uV, uW, u, u, u, u} v T P μF
          (fun x : RegularNormConcordantPair σv l μF μE => x.val.2)
          (fun x => twistedDistribution μE PiV hP A.toLinearMap x.val.1)

/-- The Hecke-weighted expansions for upper cusps trivial on the split centre, in degree at
least two, and the cyclic cuspidal fibre theorem imply the split-centre form of the stable
cuspidal spectral comparison. -/
def CyclicStableCuspidalSpectralComparisonOnSplitCentreHeckeReductionStatement : Prop :=
  CyclicCuspidalFiberStatement.{u, u, uV, uV} →
  CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement.{u, uV, uW} →
  CyclicStableCuspidalSpectralComparisonOnSplitCentre.{u, uV, uW}

set_option maxHeartbeats 1600000 in
/-- Proof of `CyclicStableCuspidalSpectralComparisonOnSplitCentreHeckeReductionStatement`:
apply the degree-one comparison or assemble the Hecke-weighted expansions, according to the
cyclic degree. -/
theorem cyclicStableCuspidalSpectralComparisonOnSplitCentre_of_heckeExpansion :
    CyclicStableCuspidalSpectralComparisonOnSplitCentreHeckeReductionStatement.{u, uV, uW} := by
  intro hFiber hExpansion F E _ _ _ _ _ _ _ σ l hσ hinf v w hw v₁ v₂ hv h₁ h₂
    r T P hT hsplit hstable hsuper₁ hsuper₂ hIrred hAdmissible
  rcases Nat.lt_or_ge l 2 with hl | hl
  · obtain rfl : l = 1 := by
      have := hσ.pos
      omega
    exact cyclicStableCuspidalSpectralComparisonDegreeOne.{u, u, uV, uW}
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
    unfold CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement at hExpansion
    with_reducible_and_instances
      have hExp := hExpansion F E σ l hσ hl hinf v w hw v₁ v₂ hv h₁ h₂ r T P hT hsplit hstable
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
