import Langlands.TraceFormula.CyclicInductionSmoothFactoredSpectralComparison
import Langlands.TraceFormula.GeneralLinearGlobalizationTensorSumSpectralTrace

/-! # The common away coefficients of the cyclic induction trace sums -/

noncomputable section

universe u uι uX

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange Langlands.Hecke Langlands.HarmonicAnalysis Langlands.Unramified

namespace Langlands.TraceFormula

open GlobalizationTensor
open scoped Langlands.TraceFormula.PlaceCompletion

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

open CyclicInductionFactored

attribute [local instance] CyclicInductionFactored.factoredSpectralAffine
  CyclicInductionFactored.factoredSpectralSmooth CyclicInductionFactored.factoredSpectralMeasurable
  CyclicInductionFactored.factoredSpectralBorel CyclicInductionFactored.factoredSpectralLocallyCompact
  CyclicInductionFactored.factoredSpectralTotallyDisconnected
  CyclicInductionFactored.factoredSpectralHaar

section Comparison

open Langlands.JacquetLanglands

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

attribute [local instance] CyclicInductionFactored.factoredSpectralMatrixMeasurable
  CyclicInductionFactored.factoredSpectralMatrixBorel

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin (l + 1)) K L) (m : ℕ)

set_option hygiene false in
local notation "N" => ((m + 1) * l + m + 1)
set_option hygiene false in
local notation "Hₙ" => cyclicBaseGroup L (m + 1)
set_option hygiene false in
local notation "Gₙ" => cyclicBaseGroup K N
set_option hygiene false in
local notation "G'" => cyclicBaseGroup K ((m + 1) * (l + 1))

variable (hPDL hPDK : ParabolicDynamicStatement.{u})
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₙ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure (normOneSubgroup L Hₙ)).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG) [(Measure.haar : Measure (normOneSubgroup K Gₙ)).IsMulRightInvariant]
  (detChar : HeckeCharacter K) (hdetChar : detChar.HasFiniteOrder)
  (μG : (i : Place K) → Measure (GeneralLinear N (placeCompletion K i)))
  (μH : (i : Place K) → Measure (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i)))
  (Δ : (i : Place K) → GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i) → ℂ)
  (νK : Measure (InfiniteAdelicGL K N)) (νL : Measure (InfiniteAdelicGL L (m + 1)))
  (s : Finset (Langlands.Global.FinitePlace K)) (c : ℝ)

set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s
set_option hygiene false in
local notation "TailK" => {p : Langlands.Global.FinitePlace K // p ∉ s}
set_option hygiene false in
local notation "TailL" => {w : Langlands.Global.FinitePlace L // w ∉ SU}
set_option hygiene false in
local notation "dK" => GeneralLinearGroupPoints.infiniteHomeomorph K N
set_option hygiene false in
local notation "dL" => GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)
set_option hygiene false in
local notation "mInfK" => νK.map (dK).symm
set_option hygiene false in
local notation "mInfL" => νL.map (dL).symm
set_option hygiene false in
local notation "hGL" => isConnectedReductive_generalLinear L (Fin (m + 1))
set_option hygiene false in
local notation "hGK" => isConnectedReductive_generalLinear K (Fin N)
set_option hygiene false in
local notation "SL" => fullAEL2CuspidalSubmodule L Hₙ hPDL hGL TH iH hiH IH eH hcH
set_option hygiene false in
local notation "UL" => baseSpectralIntegralSubgroup L (m + 1)
set_option hygiene false in
local notation "UK" => baseSpectralIntegralSubgroup K N
set_option hygiene false in
local notation "FactorsL" P => RestrictedCuspidalTraceFactors L Hₙ hPDL hGL TH iH hiH IH eH hcH
  UL (baseSpectralFiniteHaar L (m + 1)) mInfL Measure.haar P
set_option hygiene false in
local notation "FactorsK" P => RestrictedCuspidalTraceFactors K Gₙ hPDK hGK TG iG hiG IG eG hcG
  UK (baseSpectralFiniteHaar K N) mInfK Measure.haar P
set_option hygiene false in
local notation "ωK" => (adelicUnitaryDeterminant K N detChar hdetChar).toMonoidHom
set_option hygiene false in
local notation "hΓK" =>
  adelicUnitaryDeterminant_trivial_positiveRational K N detChar hdetChar TG iG IG eG
set_option hygiene false in
local notation "hωK" => (adelicUnitaryDeterminant K N detChar hdetChar).continuous
set_option hygiene false in
local notation "SpectraK" => GeneralLinearCharacterCuspidalSpectra K N hPDK TG iG hiG IG eG hcG ωK
  hΓK (adelicUnitaryDeterminant K N detChar hdetChar).continuous
  (adelicUnitaryDeterminant_trivial_radical K N detChar hdetChar hPDK)
set_option hygiene false in
local notation "JL" => (positiveQuotientCharacterMultiplier K (cyclicBaseGroup K ((m + 1) * (l + 1)))
  TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "JK" => (positiveQuotientCharacterMultiplier K Gₙ TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "FixedK" D => {Q : (D).summands // (D).perm Q = Q}
set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin (l + 1)) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) (m + 1)
set_option hygiene false in
local notation "ωloc[" i "]" => MonoidHom.comp ωK ((AdelicGroupPoints.ofPlace K Gₙ i).comp
  (localGLEquiv K N i).symm.toMonoidHom)
set_option hygiene false in
local notation "unitL" => fun w => TestFunction.characteristic (UL w).isClopen
  (isCompact_glIntegralSubgroup L (m + 1) w)
set_option hygiene false in
local notation "unitK" => fun p => TestFunction.characteristic (UK p).isClopen
  (isCompact_glIntegralSubgroup K N p)

set_option hygiene false in local notation "Iₛ" C:max =>
  {Q // ∀ w : TailL, fixedVectors ((C Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥}
set_option hygiene false in local notation "Jₛ" D:max C:max =>
  {Q : FixedK D // ∀ p : TailK, fixedVectors ((C Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥}
set_option hygiene false in local notation "TrL[" C "," w "]" =>
  Character.distribution (baseSpectralFiniteHaar L (m + 1) w) ((C).ρ w) ((C).admissible w)
set_option hygiene false in local notation "TrK[" C "," A "," p "]" =>
  twistedDistribution (baseSpectralFiniteHaar K N p) ((C).ρ p) ((C).admissible p) ((A) p).toLinearMap
set_option hygiene false in local notation "SelTest" a:max f:max cU:max =>
  pullbackCompactAdelicTensor L (m + 1) (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1)).toHomeomorph
    a (finiteTestSum L (m + 1) cU (fun k => compactFiniteGlobalizationTest L (m + 1) SU (f k)))

private theorem factored_prod_eq_mul {V : Type*} [DecidableEq V] (S : Finset V) (p : V) (hp : p ∈ S)
    (z : ℂ) (f f₀ : V → ℂ) (t : ℂ) (hAt : f p = t)
    (hAway : ∀ q ∈ S.erase p, f q = f₀ q) :
    z * (∏ q ∈ S, f q) = (z * (∏ q ∈ S.erase p, f₀ q)) * t := by
  have hProd := Finset.prod_congr (s₁ := S.erase p) rfl hAway
  rw [← Finset.prod_erase_mul S f hp, hAt, hProd, mul_assoc]

set_option maxHeartbeats 8500000 in
/-- The factored Hecke comparisons and a nonzero selecting trace have the same
upper coefficients away from the distinguished completion. The lower
coefficients away from the distinguished place are uniform in the tests. -/
def CyclicInductionFactoredFibreSpectralWeightsStatement : Prop :=
  ∀ (DL : Set (Submodule ℂ SL)) [∀ Q : DL, CompleteSpace Q.val] (CL : ∀ Q : DL, FactorsL Q.val)
    (χL : Iₛ CL → (w : TailL) → SphericalHeckeAlgebra (CompletionPadic.padicField w.1) m →ₐ[ℂ] ℂ),
    CuspidalSphericalExpansionSums L m hPDL TH iH hiH IH eH hcH mInfL Measure.haar SU DL CL χL →
  ∀ (DK : SpectraK) [∀ Q : DK.summands, CompleteSpace Q.val] (CK : ∀ Q : FixedK DK, FactorsK Q.val.val)
    (badK : (FixedK DK) → Finset (Langlands.Global.FinitePlace K))
    (AK : ∀ (Q : FixedK DK) p, (CK Q).V p ≃ₗ[ℂ] (CK Q).V p) (cK : (FixedK DK) → ℂ)
    (χK : Jₛ DK CK → (p : TailK) →
      SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m) →ₐ[ℂ] ℂ),
    DeterminantSphericalExpansionSums K ((m + 1) * l + m) hPDK TG iG hiG IG eG hcG mInfK Measure.haar s
      detChar hdetChar DK CK badK AK cK χK →
    (∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
      ∀ (f : C_c(AdelicGroupPoints L Hₙ, ℂ)) (φ : C_c(AdelicGroupPoints K Gₙ, ℂ)),
        CyclicInductionMatchingAtLevel K L (l + 1) b (m + 1) ωK μG μH Δ
          (numberFieldLevelPlaces K s') f φ →
        CyclicInductionSimpleExpansions K L (l + 1) b (m + 1)
          TH iH hiH IH eH hcH TG iG hiG IG eG hcG f φ →
        CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH TG iG hiG IG eG hcG
          JL c f φ) →
    νK.IsHaarMeasure → νL.IsHaarMeasure →
  ∀ (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ))
    (bL : ∀ a : Langlands.Global.InfinitePlace K,
      C_c(GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inl a)), ℂ))
    (aK : ArchimedeanGL.SmoothCompactKernel K N) (aL : ArchimedeanGL.SmoothCompactKernel L (m + 1)),
    (∀ g, aK.val.val g = archimedeanTensorTest K N bK g) →
    (∀ g, aL.val.val g = ∏ a, bL a (infiniteLocalGL K L (m + 1) a g)) →
    (∀ a : Langlands.Global.InfinitePlace K,
      AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a)) (μG (.inl a))
        (μH (.inl a)) (bK a) (bL a)) →
  ∀ (_hbK : Integrable ((archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) ∘ dK) mInfK)
    (_hbL : Integrable (aL.val.val ∘ dL) mInfL)
    (p₀ : s) (w₀ : SU) {Idx : Type uι} [Fintype Idx] (cU : Idx → ℂ)
    (fL₀ : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (fSel : SchwartzBruhat (FiniteLocalGL L (m + 1) w₀)),
    (∀ k, fL₀ k w₀ = fSel) →
    (∃ w : SU, ∀ k, HasVanishingConstantTerms (fL₀ k w : FiniteLocalGL L (m + 1) w → ℂ)) →
    (∃ w : SU, ∀ k g, fL₀ k w g ≠ 0 → IsRegularElliptic g) →
    (∀ hf : Integrable (SelTest aL fL₀ cU) (Measure.haar : Measure (AdelicGroupPoints L Hₙ)),
      operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hf) ≠ 0) →
  ∀ (fK₀ : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) {X : Type uX}
    (fK : X → ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v))
    (fL : X → Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (gL : X → SchwartzBruhat (FiniteLocalGL L (m + 1) w₀))
    (FU : X → ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)))),
    (∀ (x : X) (v : s), v ≠ p₀ → fK x v = fK₀ v) →
    (∀ (x : X) (k : Idx) (w : SU), w ≠ w₀ → fL x k w = fL₀ k w) →
    (∀ x k, fL x k w₀ = gL x) →
    (∀ x (y : ∀ v : s, GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L (m + 1) s (fL x k) v (y v) =
        ∏ v, FU x v (y v)) →
    (∀ (x : X) (v : s), AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK x v) (FU x v)) →
    (∀ x, ∃ v₀ : s, (∀ g, fK x v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU x v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h)) →
    (∀ x, ∃ v : s, HasVanishingConstantTerms (fK x v : FiniteLocalGL K N v → ℂ)) →
    (∀ x, ∃ w : SU, ∀ k, HasVanishingConstantTerms (fL x k w : FiniteLocalGL L (m + 1) w → ℂ)) →
    (∀ x, ∃ v : s, ∀ g, fK x v g ≠ 0 → IsRegularElliptic g) →
    (∀ x, ∃ w : SU, ∀ k g, fL x k w g ≠ 0 → IsRegularElliptic g) →
    ∃ (a : Iₛ CL → ℂ) (coeffK : Jₛ DK CK → ℂ),
      (∃ z, HasSum (fun Q => a Q *
        TrL[CL Q.1, w₀.1] (baseSpectralFiniteTest L (m + 1) w₀.1 fSel)) z ∧ z ≠ 0) ∧
      ∀ (x : X) (T : Finset TailK)
        (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
        (u : ∀ p : TailK,
          (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ),
        (∀ p ∈ T, AreWeightedTransferMatching emb[.inr p.1] ωloc[.inr p.1] (Δ (.inr p.1))
          (μG (.inr p.1)) (μH (.inr p.1)) (finiteSphericalTest p.1 ((m + 1) * l + m) (h p))
          (fun y : GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p.1)) =>
            (u p).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
              finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) y q))) →
        ∃ A B : ℂ,
          HasSum (fun Q =>
            (a Q * TrL[CL Q.1, w₀.1] (baseSpectralFiniteTest L (m + 1) w₀.1 (gL x))) *
              ∏ p ∈ T, (u p).sum fun α z => z * ∏ q, χL Q (tailPlaceAbove K L p q) (α q)) A ∧
          HasSum (fun Q =>
            (coeffK Q * TrK[CK Q.1, AK Q.1, p₀.1] (baseSpectralFiniteTest K N p₀.1 (fK x p₀))) *
              ∏ p ∈ T, χK Q p (h p)) B ∧
          A = ((l + 1 : ℕ) : ℂ) * (c : ℂ) * B

set_option maxHeartbeats 16500000 in
theorem cyclicInductionFactoredFibreSpectralWeights :
    CyclicInductionFactoredFibreSpectralWeightsStatement.{u,uι,uX} K L l b m hPDL hPDK
      TH iH hiH IH eH hcH TG iG hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c := by
  classical
  intro DL _ CL χL hLexp DK _ CK badK AK cK χK hKexp hS hνK hνL bK bL aK aL haK haL hArch hbK hbL
    p₀ w₀ Idx _ cU fL₀ fSel hSel hCusp₀ hEll₀ hNonzero fK₀ X fK fL gL FU hAwayK hAwayL hAtL
    hFinSum hMatch hReg hCuspK hCuspL hEllK hEllL
  let ltrace (Q : Iₛ CL) (f : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
      (k : Idx) (w : Langlands.Global.FinitePlace L) :=
    TrL[CL Q.1, w] (if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (f k ⟨w, hw⟩) else unitL w)
  let ktrace (Q : Jₛ DK CK) (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v))
      (p : Langlands.Global.FinitePlace K) :=
    TrK[CK Q.1, AK Q.1, p] (if hp : p ∈ s then baseSpectralFiniteTest K N p (f ⟨p, hp⟩) else unitK p)
  let a (Q : Iₛ CL) := ∑ k, cU k * (((CL Q.1).scale : ℂ) *
    archimedeanFactorTrace (C := CL Q.1) (hb := hbL) *
    ∏ w ∈ (SU ∪ (CL Q.1).exceptional).erase w₀.1, ltrace Q fL₀ k w)
  let b₀ (Q : Jₛ DK CK) := cK Q.1 * archimedeanFactorTrace (C := CK Q.1) (hb := hbK) *
    ∏ p ∈ (s ∪ badK Q.1).erase p₀.1, ktrace Q fK₀ p
  have hl (Q : Iₛ CL)
      (f : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
      (g : SchwartzBruhat (FiniteLocalGL L (m + 1) w₀))
      (hAt : ∀ k, f k w₀ = g) (hAway : ∀ k w, w ≠ w₀ → f k w = fL₀ k w) :
      (∑ k, cU k * (((CL Q.1).scale : ℂ) * archimedeanFactorTrace (C := CL Q.1) (hb := hbL) *
        ∏ w ∈ SU ∪ (CL Q.1).exceptional, ltrace Q f k w)) =
        a Q * TrL[CL Q.1, w₀.1] (baseSpectralFiniteTest L (m + 1) w₀.1 g) := by
    rw [show a Q = _ from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    refine (congrArg (cU k * ·) ?_).trans (mul_assoc _ _ _).symm
    apply factored_prod_eq_mul _ w₀.1 (Finset.mem_union_left _ w₀.2)
    · simp only [ltrace, dite_eq_left w₀.2, hAt]
    · intro w hw
      by_cases hw' : w ∈ SU
      · have hw₀ : (⟨w, hw'⟩ : SU) ≠ w₀ := fun h =>
          (Finset.mem_erase.mp hw).1 (congrArg Subtype.val h)
        simp only [ltrace, dite_eq_left hw', hAway k _ hw₀]
      · simp only [ltrace, dite_eq_right hw']
  have hk (Q : Jₛ DK CK) (x : X) :
      cK Q.1 * archimedeanFactorTrace (C := CK Q.1) (hb := hbK) *
        (∏ p ∈ s ∪ badK Q.1, ktrace Q (fK x) p) =
        b₀ Q * TrK[CK Q.1, AK Q.1, p₀.1] (baseSpectralFiniteTest K N p₀.1 (fK x p₀)) := by
    apply factored_prod_eq_mul (s ∪ badK Q.1) p₀.1 (Finset.mem_union_left _ p₀.2)
    · simp only [ktrace, dite_eq_left p₀.2]
    · intro p hp
      by_cases hp' : p ∈ s
      · have hp₀ : (⟨p, hp'⟩ : s) ≠ p₀ := fun h =>
          (Finset.mem_erase.mp hp).1 (congrArg Subtype.val h)
        simp only [ktrace, dite_eq_left hp', hAwayK x _ hp₀]
      · simp only [ktrace, dite_eq_right hp']
  refine ⟨a, b₀, ?_, ?_⟩
  · obtain ⟨wc, hwc⟩ := hCusp₀
    obtain ⟨we, hwe⟩ := hEll₀
    obtain ⟨hf, _, hSum⟩ :=
      generalLinearGlobalizationTensorSumSpectralTrace L m hPDL TH iH hiH IH eH hcH νL SU
        hνL DL CL χL hLexp aL hbL cU fL₀ wc we hwc hwe
    exact ⟨_, hSum.congr_fun fun Q => (hl Q fL₀ fSel hSel (fun _ _ _ => rfl)).symm, hNonzero hf⟩
  · intro x T h u hT
    obtain ⟨A, B, hA, hB, hEq⟩ := cyclicInductionKernelFactoredSpectralComparison
      K L l b m hPDL hPDK TH iH hiH IH eH hcH TG iG hiG IG eG hcG detChar hdetChar
      μG μH Δ νK νL s c DL CL χL hLexp DK CK badK AK cK χK hKexp hS hνK hνL bK bL ⟨aK, haK⟩
      aL haL hArch (fK x) cU (fL x) (FU x) (hFinSum x) (hMatch x) (hReg x)
      (hCuspK x) (hCuspL x) (hEllK x) (hEllL x) hbK hbL T h u hT
    refine ⟨A, B, hA.congr_fun fun Q => ?_, hB.congr_fun fun Q => ?_, hEq⟩
    · exact congrArg (· * _) ((hl Q (fL x) (gL x) (hAtL x) (hAwayL x)).symm)
    · exact congrArg (· * _) (hk Q x).symm

end Comparison

end Langlands.TraceFormula

