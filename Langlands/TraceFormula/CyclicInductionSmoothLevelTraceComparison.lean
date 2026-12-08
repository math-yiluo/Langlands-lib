import Langlands.TraceFormula.CyclicInductionSmoothFactoredSpectralComparison
import Langlands.TraceFormula.CyclicInductionSmoothTensorTraceComparison
import Batteries.Tactic.OpenPrivate

/-! # Smooth archimedean kernels in the level trace comparison for cyclic induction -/

noncomputable section

universe u uι

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange Langlands.Hecke Langlands.HarmonicAnalysis Langlands.Unramified

namespace Langlands.TraceFormula.CyclicInductionFactored

open GlobalizationTensor
open scoped Langlands.TraceFormula.PlaceCompletion

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

open private groupedUpperLevelTest_eq groupedLevelTraceComparison from
  Langlands.TraceFormula.CyclicInductionSmoothFactoredSpectralComparison

attribute [local instance] factoredSpectralAffine
  factoredSpectralSmooth
  factoredSpectralMeasurable
  factoredSpectralBorel
  factoredSpectralLocallyCompact
  factoredSpectralTotallyDisconnected
  factoredSpectralHaar

section Comparison

open Langlands.JacquetLanglands

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

attribute [local instance] factoredSpectralMatrixMeasurable factoredSpectralMatrixBorel

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin (l + 1)) K L) (m : ℕ)

section TailPlaces

set_option hygiene false in
local notation "Tl[" s "]" => {p : Langlands.Global.FinitePlace K // p ∉ s}
set_option hygiene false in
local notation "Tu[" s "]" =>
  {w : Langlands.Global.FinitePlace L // w ∉ numberFieldExceptionalPreimage (L := L) s}
set_option hygiene false in
local notation "SHA[" q "]" => SphericalHeckeAlgebra (CompletionPadic.padicField q) m

/-- The upper tensor test at the places above `s ∪ T` for an index `k` is the restricted test of
the spherical insertion at the places above `T` into the fixed tests `fL k.1`. -/
theorem upperLevelTest_eq_of_kernel {s : Finset (Langlands.Global.FinitePlace K)} (T : Finset Tl[s])
    (aL : C_c(InfiniteAdelicGL L (m + 1), ℂ))
    {Idx : Type*}
    (fL : Idx → ∀ w : numberFieldExceptionalPreimage (L := L) s,
      SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (u : ∀ p : Tl[s], (∀ q : FinitePlacesAbove L p.1, SHA[q.1]) →₀ ℂ)
    (k : Idx × (∀ p : T, (u p.1).support)) :
    (fun g => test L (m + 1) (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        aL (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g)) =
      restrictedSpectralTest L
        (restrictedSphericalLevel L (numberFieldExceptionalPreimage (L := L) s)
          (tailPlacesAbove K L T))
        (baseSpectralIntegralSubgroup L (m + 1))
        ((aL : InfiniteAdelicGL L (m + 1) → ℂ) ∘
          GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1))
        (restrictedSphericalFiniteTests L (baseSpectralIntegralSubgroup L (m + 1))
          (isCompact_glIntegralSubgroup L (m + 1)) (numberFieldExceptionalPreimage (L := L) s)
          (fun w : Tu[s] => baseSpectralSphericalTest L m w.1)
          (fun w => if hw : w ∈ numberFieldExceptionalPreimage (L := L) s then
            baseSpectralFiniteTest L (m + 1) w (fL k.1 ⟨w, hw⟩) else
            TestFunction.characteristic (baseSpectralIntegralSubgroup L (m + 1) w).isClopen
              (isCompact_glIntegralSubgroup L (m + 1) w))
          (tailPlacesAbove K L T) (tailSphericalElement K L m u k.2)) :=
  groupedUpperLevelTest_eq K L m s T aL fL u k

end TailPlaces

set_option hygiene false in
local notation "N" => ((m + 1) * l + m + 1)
set_option hygiene false in
local notation "Hₙ" => cyclicBaseGroup L (m + 1)
set_option hygiene false in
local notation "Gₙ" => cyclicBaseGroup K N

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
local notation "dL" => GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)
set_option hygiene false in
local notation "hGL" => isConnectedReductive_generalLinear L (Fin (m + 1))
set_option hygiene false in
local notation "SL" => fullAEL2CuspidalSubmodule L Hₙ hPDL hGL TH iH hiH IH eH hcH
set_option hygiene false in
local notation "ωK" => (adelicUnitaryDeterminant K N detChar hdetChar).toMonoidHom
set_option hygiene false in
local notation "hΓK" =>
  adelicUnitaryDeterminant_trivial_positiveRational K N detChar hdetChar TG iG IG eG
set_option hygiene false in
local notation "JL" => (positiveQuotientCharacterMultiplier K (cyclicBaseGroup K ((m + 1) * (l + 1)))
  TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin (l + 1)) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) (m + 1)
set_option hygiene false in
local notation "ωloc[" i "]" => MonoidHom.comp ωK ((AdelicGroupPoints.ofPlace K Gₙ i).comp
  (localGLEquiv K N i).symm.toMonoidHom)
set_option hygiene false in
local notation "hωK" => (adelicUnitaryDeterminant K N detChar hdetChar).continuous

omit [(Measure.haar : Measure (normOneSubgroup L Hₙ)).IsMulRightInvariant]
  [(Measure.haar : Measure (normOneSubgroup K Gₙ)).IsMulRightInvariant] in
/-- Spherical insertion preserves regular support and constant-term vanishing
at the retained places. Matching holds there and at all inserted places. -/
private theorem levelLocalConditions
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) {Idx : Type uι} [Fintype Idx]
    (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))))
    (hFin : ∀ v : s, AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK v) (FU v))
    (hv₀ : ∃ v₀ : s, (∀ g, fK v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h))
    (hcK : ∃ v : s, HasVanishingConstantTerms (fK v : FiniteLocalGL K N v → ℂ))
    (hcL : ∃ w : SU, ∀ k, HasVanishingConstantTerms (fL k w : FiniteLocalGL L (m + 1) w → ℂ))
    (heK : ∃ v : s, ∀ g, fK v g ≠ 0 → IsRegularElliptic g)
    (heL : ∃ w : SU, ∀ k g, fL k w g ≠ 0 → IsRegularElliptic g)
    (T : Finset TailK)
    (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
    (u : ∀ p : TailK,
      (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ)
    (hT : ∀ p ∈ T, AreWeightedTransferMatching emb[.inr p.1] ωloc[.inr p.1] (Δ (.inr p.1))
      (μG (.inr p.1)) (μH (.inr p.1)) (finiteSphericalTest p.1 ((m + 1) * l + m) (h p))
      (fun x : GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p.1)) =>
        (u p).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
          finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) x q))) :
    (∀ (v : restrictedSphericalLevel K s T),
      AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1)) (μG (.inr v.1))
        (μH (.inr v.1)) (levelLowerTests K ((m + 1) * l + m) T fK h v)
        (levelMiddleTests K L m T FU u v)) ∧
    (∃ v₀ : restrictedSphericalLevel K s T,
      (∀ g, levelLowerTests K ((m + 1) * l + m) T fK h v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ x, levelMiddleTests K L m T FU u v₀ x ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] x)) ∧
    (∃ v : restrictedSphericalLevel K s T, HasVanishingConstantTerms
      (levelLowerTests K ((m + 1) * l + m) T fK h v : FiniteLocalGL K N v → ℂ)) ∧
    (∃ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      ∀ k, HasVanishingConstantTerms
        (levelUpperTests K L m T fL u k w : FiniteLocalGL L (m + 1) w → ℂ)) ∧
    (∃ v : restrictedSphericalLevel K s T,
      ∀ g, levelLowerTests K ((m + 1) * l + m) T fK h v g ≠ 0 → IsRegularElliptic g) ∧
    (∃ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      ∀ k g, levelUpperTests K L m T fL u k w g ≠ 0 → IsRegularElliptic g) := by
  have hss' : s ⊆ restrictedSphericalLevel K s T := Finset.subset_union_left
  have hSU (w : Langlands.Global.FinitePlace L) (hw : w ∈ SU) :
      w ∈ numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T) := by
    rw [mem_numberFieldExceptionalPreimage] at hw ⊢
    exact hss' hw
  have hFin' (v : restrictedSphericalLevel K s T) :
      AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1)) (μG (.inr v.1))
        (μH (.inr v.1)) (levelLowerTests K ((m + 1) * l + m) T fK h v)
        (levelMiddleTests K L m T FU u v) := by
    by_cases hv : v.1 ∈ s
    · rw [levelLowerTests_of_mem K _ T fK h v hv, levelMiddleTests_of_mem K L m T FU u v hv]
      exact hFin ⟨v.1, hv⟩
    · rw [levelLowerTests_of_not_mem K _ T fK h v hv,
        levelMiddleTests_coe_of_not_mem K L m T FU u v hv]
      exact hT ⟨v.1, hv⟩ (tail_mem_of_mem_level v.2 hv)
  have hv₀' : ∃ v₀ : restrictedSphericalLevel K s T,
      (∀ g, levelLowerTests K ((m + 1) * l + m) T fK h v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ x, levelMiddleTests K L m T FU u v₀ x ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] x) := by
    obtain ⟨v₀, h₁, h₂⟩ := hv₀
    refine ⟨⟨v₀.1, hss' v₀.2⟩, ?_, ?_⟩
    · rw [levelLowerTests_of_mem K _ T fK h ⟨v₀.1, hss' v₀.2⟩ v₀.2]
      exact h₁
    · rw [levelMiddleTests_of_mem K L m T FU u ⟨v₀.1, hss' v₀.2⟩ v₀.2]
      exact h₂
  have hcK' : ∃ v : restrictedSphericalLevel K s T, HasVanishingConstantTerms
      (levelLowerTests K ((m + 1) * l + m) T fK h v : FiniteLocalGL K N v → ℂ) := by
    obtain ⟨v, hv⟩ := hcK
    refine ⟨⟨v.1, hss' v.2⟩, ?_⟩
    rw [levelLowerTests_of_mem K _ T fK h ⟨v.1, hss' v.2⟩ v.2]
    exact hv
  have hcL' : ∃ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      ∀ k, HasVanishingConstantTerms
        (levelUpperTests K L m T fL u k w : FiniteLocalGL L (m + 1) w → ℂ) := by
    obtain ⟨w, hw⟩ := hcL
    refine ⟨⟨w.1, hSU w.1 w.2⟩, fun k => ?_⟩
    rw [levelUpperTests_of_mem K L m T fL u k ⟨w.1, hSU w.1 w.2⟩ w.2]
    exact hw k.1
  have heK' : ∃ v : restrictedSphericalLevel K s T,
      ∀ g, levelLowerTests K ((m + 1) * l + m) T fK h v g ≠ 0 → IsRegularElliptic g := by
    obtain ⟨v, hv⟩ := heK
    refine ⟨⟨v.1, hss' v.2⟩, ?_⟩
    rw [levelLowerTests_of_mem K _ T fK h ⟨v.1, hss' v.2⟩ v.2]
    exact hv
  have heL' : ∃ w : numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T),
      ∀ k g, levelUpperTests K L m T fL u k w g ≠ 0 → IsRegularElliptic g := by
    obtain ⟨w, hw⟩ := heL
    refine ⟨⟨w.1, hSU w.1 w.2⟩, fun k => ?_⟩
    rw [levelUpperTests_of_mem K L m T fL u k ⟨w.1, hSU w.1 w.2⟩ w.2]
    exact hw k.1
  exact ⟨hFin', hv₀', hcK', hcL', heK', heL'⟩

set_option maxHeartbeats 1600000 in
/-- At every enlarged level the comparison of matching compact tests with simple expansions gives the smooth
trace identity for the spherical insertions. -/
def CyclicInductionSmoothLevelTraceComparisonStatement : Prop :=
  ∀ (_hS : ∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
      ∀ (f : C_c(AdelicGroupPoints L Hₙ, ℂ)) (φ : C_c(AdelicGroupPoints K Gₙ, ℂ)),
      CyclicInductionMatchingAtLevel K L (l + 1) b (m + 1) ωK μG μH Δ
        (numberFieldLevelPlaces K s') f φ →
      CyclicInductionSimpleExpansions K L (l + 1) b (m + 1)
        TH iH hiH IH eH hcH TG iG hiG IG eG hcG f φ →
      CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH TG iG hiG IG eG hcG
        JL c f φ)
    (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ))
    (bL : ∀ a : Langlands.Global.InfinitePlace K,
      C_c(GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inl a)), ℂ))
    (aK : ArchimedeanGL.SmoothCompactKernel K N) (aL : ArchimedeanGL.SmoothCompactKernel L (m + 1))
    (_haK : ∀ g, aK.val.val g = archimedeanTensorTest K N bK g)
    (_haL : ∀ g, aL.val.val g = ∏ a, bL a (infiniteLocalGL K L (m + 1) a g))
    (_hArch : ∀ a : Langlands.Global.InfinitePlace K,
      AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a)) (μG (.inl a))
        (μH (.inl a)) (bK a) (bL a))
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) {Idx : Type uι} [Fintype Idx]
    (cU : Idx → ℂ) (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))))
    (_hSum : ∀ x : ∀ v : s, GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L (m + 1) s (fL k) v (x v) =
        ∏ v, FU v (x v))
    (_hFin : ∀ v : s, AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK v) (FU v))
    (_hv₀ : ∃ v₀ : s, (∀ g, fK v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h))
    (_hcK : ∃ v : s, HasVanishingConstantTerms (fK v : FiniteLocalGL K N v → ℂ))
    (_hcL : ∃ w : SU, ∀ k, HasVanishingConstantTerms (fL k w : FiniteLocalGL L (m + 1) w → ℂ))
    (_heK : ∃ v : s, ∀ g, fK v g ≠ 0 → IsRegularElliptic g)
    (_heL : ∃ w : SU, ∀ k g, fL k w g ≠ 0 → IsRegularElliptic g)
    (T : Finset TailK)
    (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
    (u : ∀ p : TailK,
      (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ)
    (_hT : ∀ p ∈ T, AreWeightedTransferMatching emb[.inr p.1] ωloc[.inr p.1] (Δ (.inr p.1))
      (μG (.inr p.1)) (μH (.inr p.1)) (finiteSphericalTest p.1 ((m + 1) * l + m) (h p))
      (fun x : GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p.1)) =>
        (u p).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
          finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) x q))),
    (∀ k : Idx × (∀ p : T, (u p.1).support), ∃ hk : Integrable (fun g => test L (m + 1)
        (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        (kernelTest L (m + 1) aL) (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g))
        (Measure.haar : Measure (AdelicGroupPoints L Hₙ)),
      IsTraceClass (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hk) ∧
      ∀ x, haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hk x ∈ SL) ∧
    ∃ (hF : Integrable (fun g => ∑ k : Idx × (∀ p : T, (u p.1).support),
        (cU k.1 * ∏ p, u p.1 (k.2 p).1) * test L (m + 1)
          (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
          (kernelTest L (m + 1) aL) (levelUpperTests K L m T fL u k)
          (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g))
        (Measure.haar : Measure (AdelicGroupPoints L Hₙ))) (z : ℂ),
      LowerLevelPackage K N hPDK TG iG hiG IG eG hcG ωK hΓK hωK (restrictedSphericalLevel K s T)
        bK (levelLowerTests K ((m + 1) * l + m) T fK h) z ∧
      operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hF) =
        ((l + 1 : ℕ) : ℂ) * (c : ℂ) * z

set_option maxHeartbeats 8000000 in
theorem smoothLevelTraceComparison :
    CyclicInductionSmoothLevelTraceComparisonStatement.{u, uι} K L l b m hPDL hPDK
      TH iH hiH IH eH hcH TG iG hiG IG eG hcG detChar hdetChar μG μH Δ s c := by
  intro hS bK bL aK aL haK haL hArch fK Idx _ cU fL FU hSum hFin hv₀ hcK hcL heK heL T h u hT
  exact groupedLevelTraceComparison K L l b m hPDL hPDK TH iH hiH IH eH hcH
    TG iG hiG IG eG hcG detChar hdetChar μG μH Δ s c hS bK bL aK aL haK haL
    hArch fK cU fL FU hSum hFin hv₀ hcK hcL heK heL T h u hT

end Comparison

end Langlands.TraceFormula.CyclicInductionFactored
