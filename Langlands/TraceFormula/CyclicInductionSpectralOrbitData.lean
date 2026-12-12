import Langlands.TraceFormula.CyclicInductionAdelicDetCharacter
import Langlands.TraceFormula.CyclicInductionFactoredSpectralLevel
import Langlands.TraceFormula.CyclicInductionInfiniteTraceDetection

/-! # Archimedean trace detection on cuspidal factors -/

noncomputable section

universe u uι

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Langlands.TraceFormula.PlaceCompletion
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.GroupSchemeFunctions Langlands.BaseChange
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.JacquetLanglands
open NumberField (InfinitePlace)

namespace Langlands.TraceFormula

open CyclicInductionFactored

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

attribute [local instance] factoredSpectralAffine factoredSpectralSmooth factoredSpectralMeasurable
  factoredSpectralBorel factoredSpectralLocallyCompact factoredSpectralTotallyDisconnected
  factoredSpectralHaar factoredSpectralMatrixMeasurable factoredSpectralMatrixBorel
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (d m : ℕ)

set_option hygiene false in local notation "n" => (m + 1)
set_option hygiene false in local notation "H" => cyclicBaseGroup L n
set_option hygiene false in local notation "G" => cyclicBaseGroup K (n * d)
set_option hygiene false in local notation "Fᵥ" p => placeCompletion K (.inl p)
set_option hygiene false in local notation "Eᵥ" p => LocalBaseChangeAlgebra K L (.inl p)
set_option hygiene false in local notation "Gᵥ" p => GeneralLinear (n * d) (Fᵥ p)
set_option hygiene false in local notation "Hᵥ" p => GeneralLinear n (Eᵥ p)
set_option hygiene false in local notation "dL" => GeneralLinearGroupPoints.infiniteHomeomorph L n
set_option hygiene false in local notation "hGL" => isConnectedReductive_generalLinear L (Fin n)

variable (hPD : ParabolicDynamicStatement.{u})
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ H)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure (normOneSubgroup L H)).IsMulRightInvariant]
  (νL : Measure (InfiniteAdelicGL L n))

set_option hygiene false in local notation "mInfL" => νL.map (dL).symm
set_option hygiene false in local notation "SL" =>
  fullAEL2CuspidalSubmodule L H hPD hGL TH iH hiH IH eH hcH
set_option hygiene false in local notation "FactorsL" P =>
  RestrictedCuspidalTraceFactors L H hPD hGL TH iH hiH IH eH hcH
    (baseSpectralIntegralSubgroup L n) (baseSpectralFiniteHaar L n) mInfL Measure.haar P

variable {DL : Set (Submodule ℂ SL)} [∀ Q : DL, CompleteSpace Q.val]
  (CL : ∀ Q : DL, FactorsL Q.val) {J : Type uι} [Finite J] (Qj : J → DL)
  (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
  (hχFin : χ.HasFiniteOrder) (σ : L ≃ₐ[K] L) (e₀ : L)

set_option hygiene false in local notation "ωloc[" p "]" =>
  (adelicUnitaryDeterminant K (n * d) χ hχFin).toMonoidHom.comp
    ((AdelicGroupPoints.ofPlace K G (.inl p)).comp (localGLEquiv K (n * d) (.inl p)).symm.toMonoidHom)

set_option maxHeartbeats 4200000 in
/-- A single family of smooth matched tests gives strictly positive real archimedean
factor traces on a finite family of cuspidal summands. -/
def CyclicInductionSpectralOrbitDataStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (d m : ℕ) (hPD : ParabolicDynamicStatement.{u})
    (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ H)
    (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
    (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
    (hcH : IsCentral iH) [(Measure.haar : Measure (normOneSubgroup L H)).IsMulRightInvariant]
    (νL : Measure (InfiniteAdelicGL L n)) {DL : Set (Submodule ℂ SL)}
    [∀ Q : DL, CompleteSpace Q.val] (CL : ∀ Q : DL, FactorsL Q.val) {J : Type uι} [Finite J]
    (Qj : J → DL) (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχFin : χ.HasFiniteOrder) (σ : L ≃ₐ[K] L) (e₀ : L) : Prop :=
  IsCyclicAlgebra σ d → χ.HasPrescribedInfinityComponent 1 →
  (∀ p : InfinitePlace K, IsCyclicShiftSplit K L p.Completion σ d) →
  e₀ ≠ 0 → σ e₀ = (-1) ^ (n * (d - 1)) * e₀ →
  ∀ (μG : ∀ p : InfinitePlace K, Measure (Gᵥ p)) [∀ p, (μG p).IsHaarMeasure]
    (μH : ∀ p : InfinitePlace K, Measure (Hᵥ p)) [∀ p, (μH p).IsHaarMeasure]
    [νL.IsHaarMeasure],
  ∃ (φ : ∀ p : InfinitePlace K, C_c(Gᵥ p, ℂ))
    (f : ∀ p : InfinitePlace K, C_c(Hᵥ p, ℂ))
    (a : ArchimedeanGL.SmoothCompactKernel L n) (ha : Integrable (a.val.val ∘ dL) mInfL),
    (∀ p, IsSmoothInfiniteLocalTest p (φ p)) ∧
    (∀ p, AreWeightedTransferMatching
      (algebraRestrictionEmbedding (show Module.Basis (Fin d) (Fᵥ p) (Eᵥ p) from
        b.baseChange (Fᵥ p)) n) ωloc[p]
      (cyclicInductionPlaceFactor (m := n) b χ hχ σ e₀ (.inl p)) (μG p) (μH p) (φ p) (f p)) ∧
    (∀ g, a.val.val g = ∏ p, f p (infiniteLocalGL K L n p g)) ∧
    (∀ j, ∃ s : ℝ, 0 < s ∧ archimedeanFactorTrace (C := CL (Qj j)) (hb := ha) = (s : ℂ))

set_option maxHeartbeats 6500000 in
theorem cyclicInductionSpectralOrbitData :
    CyclicInductionSpectralOrbitDataStatement d m hPD TH iH hiH IH eH hcH νL CL Qj b χ hχ
      hχFin σ e₀ := by
  intro hcyc hχArch hSplit he₀ hEig μG _ μH _ _
  let : SecondCountableTopology (InfiniteAdelicGL L n) :=
    ArchimedeanUnitary.infiniteGL_secondCountableTopology L n
  let : SecondCountableTopology (InfiniteAdelicGroupPoints L H) :=
    (dL).toHomeomorph.secondCountableTopology
  let : (mInfL).IsHaarMeasure := (dL).symm.isHaarMeasure_map νL
  have hω (p : InfinitePlace K) (g : Gᵥ p) : ωloc[p] g = 1 := by
    change adelicUnitaryDeterminant K (n * d) χ hχFin
      (AdelicGroupPoints.ofPlace K G (.inl p) ((localGLEquiv K (n * d) (.inl p)).symm g)) = 1
    rw [show adelicUnitaryDeterminant K (n * d) χ hχFin _ =
      cyclicInductionAdelicDetCharacter K (n * d) χ hχ _
      from Circle.ext rfl, cyclicInductionAdelicDetCharacter_ofPlace]
    apply Circle.ext
    change (χ.infiniteComponent p (GeneralLinear.determinant g) : ℂ) = 1
    rw [χ.infiniteComponent_eq_one_of_hasPrescribedInfinityComponent_one hχArch p]
    rfl
  have hex := cyclicInductionInfiniteTraceDetection (V := fun j => (CL (Qj j)).H)
    dL (fun j => (CL (Qj j)).σ) (fun j => (CL (Qj j)).archNorm)
    (fun j x => Continuous.comp (CL (Qj j)).archCont (continuous_id.prodMk continuous_const))
    b χ hχ σ e₀ (fun p => ωloc[p])
    (Nat.succ_pos m) hcyc hχArch hSplit he₀ hEig hω (fun j => (CL (Qj j)).archIrreducible.1)
    μG μH mInfL
  obtain ⟨φ, f, a, ha, hsmooth, hmatch, htensor, htrace⟩ := hex
  refine ⟨φ, f, a, ha, hsmooth, hmatch, htensor, fun j => ?_⟩
  have hocc := (CL (Qj j)).archOccurrence
  obtain ⟨i, -, hi⟩ := hocc
  have htc := schemeArchimedeanTraceTransport L H hPD hGL TH iH hiH IH eH hcH L n
    (GeneralLinearGroupPoints.adelicHomeomorph L n) dL νL
    (CL (Qj j)).σ (CL (Qj j)).archNorm (CL (Qj j)).archMeas
    (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite L n)
    (generalLinearCuspidalArchimedeanTraceClass L m hPD hGL TH iH hiH IH eH hcH)
    (CL (Qj j)).archIrreducible ⟨i, hi⟩ a ha
  exact htrace j htc

end Langlands.TraceFormula
