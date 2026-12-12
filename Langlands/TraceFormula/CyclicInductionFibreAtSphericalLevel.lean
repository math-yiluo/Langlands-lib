import Langlands.TraceFormula.CyclicInductionFactoredFibreSpectralWeights
import Langlands.TraceFormula.CyclicInductionFibreSpectralLabels
import Langlands.TraceFormula.GeneralLinearIndexedLevelPresentations
import Langlands.TraceFormula.CyclicInductionTraceParameters
import Langlands.BaseChange.CyclicInductionFibreOfCompletionTraces
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.Representation.Character.SeparationProof

/-! # The prescribed trace fibre from selecting and comparison tensors at a fixed level -/

noncomputable section

universe uF uE uW uι

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange Langlands.Hecke Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.Correspondence
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.TraceFormula

open GlobalizationTensor
open scoped Langlands.TraceFormula.PlaceCompletion
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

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

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] [IsGalois K L]

variable [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin (l + 1)) K L) (m : ℕ)

set_option hygiene false in
local notation "N" => ((m + 1) * l + m + 1)
set_option hygiene false in
local notation "Hₙ" => cyclicBaseGroup L (m + 1)
set_option hygiene false in
local notation "Gₙ" => cyclicBaseGroup K N
set_option hygiene false in
local notation "G'" => cyclicBaseGroup K ((m + 1) * (l + 1))

variable (hPDL hPDK : ParabolicDynamicStatement.{0})
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₙ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure (normOneSubgroup L Hₙ)).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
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

set_option hygiene false in local notation "SelTest" a:max f:max cU:max =>
  pullbackCompactAdelicTensor L (m + 1) (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1)).toHomeomorph
    a (finiteTestSum L (m + 1) cU (fun k => compactFiniteGlobalizationTest L (m + 1) SU (f k)))
set_option hygiene false in local notation "rK" => ((m + 1) * l + m)

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

private local instance {A : Type*} [CommRing A] [TopologicalSpace A] (rank : ℕ) :
    MeasurableSpace (GeneralLinear rank A) := borel _
private local instance {A : Type*} [CommRing A] [TopologicalSpace A] (rank : ℕ) :
    BorelSpace (GeneralLinear rank A) := ⟨rfl⟩
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private local instance (F : Type) [Field F] [NumberField F] (rank : ℕ) :
    AddCommGroup (RationalInvariantFunctions F rank) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (rank : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F rank) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (rank : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F rank) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (rank : ℕ) :
    AddCommGroup (AutomorphicForms F rank) := Submodule.addCommGroup _
private local instance {F : Type} [Field F] [NumberField F] {rank : ℕ}
    {p : Langlands.Global.FinitePlace F} (A : LocalRealization F rank p) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

variable (σ : L ≃ₐ[K] L) (ε : L) (hUnit : detChar.IsUnitary)
variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {E : Type uE} [Field E] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
  [IsModuleTopology F E]
variable (p₀ : s) (w : FinitePlacesAbove L p₀.1) (hw : ∀ q : FinitePlacesAbove L p₀.1, q = w)
  (φ : p₀.1.adicCompletion K ≃+* F) (ψ : p₀.1.adicCompletion K ⊗[K] L ≃+* E)
  (hn : N = (m + 1) * (l + 1)) (σ₀ : E ≃ₐ[F] E) (κ : Fˣ →* Circle)
  (b₀ : Module.Basis (Fin (l + 1)) F E) (ε₀ : E)

set_option hygiene false in local notation "θ" => ψ.symm.trans (tensorUniqueCompletion p₀.1 w hw).toRingEquiv
set_option hygiene false in local notation "w₀" => (⟨w.1,
  (mem_numberFieldExceptionalPreimage s w.1).2 (by rw [finitePlacesAbove_under]; exact p₀.2)⟩ : SU)
set_option hygiene false in local notation "μp" => finiteIntegralHaar K N p₀.1
set_option hygiene false in local notation "μw" => finiteIntegralHaar L (m + 1) w.1
set_option hygiene false in local notation "G" => GeneralLinear ((m + 1) * (l + 1)) F
set_option hygiene false in local notation "H" => GeneralLinear (m + 1) E

private theorem linearEquiv_nonzero {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (B : V ≃ₗ[ℂ] V) : B.toLinearMap ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (B.injective ((LinearMap.congr_fun h v).trans (map_zero B).symm))

private theorem hasSum_of_pointwise_eq {I : Type} {f g : I → ℂ} {z : ℂ}
    (hf : HasSum f z) (h : ∀ i, f i = g i) : HasSum g z :=
  funext h ▸ hf

set_option maxHeartbeats 2300000 in
omit [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] [IsGalois K L]
  [FiniteDimensional K L] [(Measure.haar : Measure (normOneSubgroup K Gₙ)).IsMulRightInvariant]
  [(Measure.haar : Measure (normOneSubgroup L Hₙ)).IsMulRightInvariant]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem distinguished_determinant_weight (hNorm : detChar.HasNormKernel L)
    (hLocal : ∀ a : (p₀.1.adicCompletion K)ˣ, detChar.finiteComponent p₀.1 a =
      Circle.toUnits (κ (Units.map φ.toMonoidHom a)))
    (g : PlaceGroupPoints K Gₙ (.inr p₀.1)) :
    ωK (ofPlace K Gₙ (.inr p₀.1) g) =
      (κ.comp (Units.map φ.toMonoidHom)) (GeneralLinear.determinant
        (show FiniteLocalGL K N p₀.1 from localGLHomeomorph K N (.inr p₀.1) g)) := by
  let g' : FiniteLocalGL K N p₀.1 := localGLHomeomorph K N (.inr p₀.1) g
  change _ = κ (Units.map φ.toMonoidHom (GeneralLinear.determinant g'))
  exact (adelicUnitaryDeterminant_ofPlace_eq_normKernelFinitePlaceCircle hNorm N p₀.1 g).trans
    (circleToUnits_injective ((toUnits_normKernelFinitePlaceCircle hNorm p₀.1
      (GeneralLinear.determinant g')).trans (hLocal (GeneralLinear.determinant g'))))

set_option maxHeartbeats 8500000 in
/-- The nonzero ordinary selecting trace and the matched tests at one level
supply the scalar-weighted spectral comparison on the prescribed local fibre. -/
def CyclicInductionFibreAtSphericalLevelStatement
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ H W) : Prop :=
  have := ‹CharZero F›;
  have := ‹IsGalois K L›;
  IsCyclicAlgebra σ (l + 1) → IsCyclicAlgebra σ₀ (l + 1) →
  ∀ (hφ : Continuous φ) (hφ' : Continuous φ.symm),
  (∀ a : p₀.1.adicCompletion K, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
  (∀ y : p₀.1.adicCompletion K ⊗[K] L,
    ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : p₀.1.adicCompletion K ≃ₐ[K] _) σ y) = σ₀ (ψ y)) →
  ∀ (hθ : Continuous θ) (hθ' : Continuous (θ).symm),
  Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
  ε₀ ≠ 0 → σ₀ ε₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * ε₀ →
  ∀ (hNorm : detChar.HasNormKernel L),
  detChar.HasPrescribedInfinityComponent 1 →
  (∀ a : (p₀.1.adicCompletion K)ˣ, detChar.finiteComponent p₀.1 a = Circle.toUnits (κ (Units.map φ a))) →
  (∀ p : TailK, detChar.IsUnramifiedAt p.1 ∧
    (∀ q : FinitePlacesAbove L p.1, q.1.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) = 1) ∧
    HasCyclicInductionSphericalMatchingAt (m := m) p.1 σ b ε detChar hUnit) →
  (∀ p : TailK, μG (.inr p.1) = finiteIntegralHaar K N p.1 ∧
    μH (.inr p.1) = finiteWeilProductHaar K L (m + 1) p.1 ∧
    Δ (.inr p.1) = cyclicInductionPlaceFactor b detChar hUnit σ ε (.inr p.1)) →
  (∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
    ∀ (f : C_c(AdelicGroupPoints L Hₙ, ℂ)) (ξ : C_c(AdelicGroupPoints K Gₙ, ℂ)),
      CyclicInductionMatchingAtLevel K L (l + 1) b (m + 1) ωK μG μH Δ
        (numberFieldLevelPlaces K s') f ξ →
      CyclicInductionSimpleExpansions K L (l + 1) b (m + 1)
        TH iH hiH IH eH hcH TG iG hiG IG eG hcG f ξ →
      CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH TG iG hiG IG eG hcG JL c f ξ) →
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
    Integrable ((archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) ∘ dK) mInfK →
    Integrable (aL.val.val ∘ dL) mInfL →
  ∀ (g₀ : G) (fSel : SchwartzBruhat H),
    let cG := (fibreReindexedGroupEquiv p₀.1 φ hφ hφ' hn).symm.trans (continuousInnerEquiv g₀)
    let cH := (generalLinearRingEquiv (n := m + 1) θ hθ hθ').symm
    let X := CyclicInductionModelMatchingPair σ₀ κ b₀ ε₀ ((μp).map cG) ((μw).map cH)
    let f₀ := TestFunction.pullback cH.toHomeomorph fSel
    (∀ (g : E ≃ₐ[F] E) x, fSel (entrywiseAut g (m + 1) x) = fSel x) →
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (FiniteLocalGL L (m + 1) w.1) V) (hπ : IsAdmissible π),
      IsUnitarizable π → (∃ Ξ : UnitaryAdditiveCharacter (w.1.adicCompletion L),
        Whittaker.IsGeneric Ξ m π) → Character.distribution μw π hπ f₀ ≠ 0 →
      ∃ s₀ : E ≃ₐ[F] E, IsUnitaryUnramifiedDeterminantTwist ((π.comp cH.symm.toMonoidHom).comp
        (TwistedVanDijk.entrywiseContinuousAut s₀ (m + 1)).symm.toMonoidHom) τ) →
  ∀ {Idx : Type uι} [Fintype Idx] (cU : Idx → ℂ)
    (fL₀ : Idx → ∀ w' : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w')),
    (∀ k, fL₀ k w₀ = f₀) →
    (∃ w' : SU, ∀ k, HasVanishingConstantTerms (fL₀ k w' : FiniteLocalGL L (m + 1) w' → ℂ)) →
    (∃ w' : SU, ∀ k g, fL₀ k w' g ≠ 0 → IsRegularElliptic g) →
    (∀ hf : Integrable (SelTest aL fL₀ cU) (Measure.haar : Measure (AdelicGroupPoints L Hₙ)),
      operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ hf) ≠ 0) →
  ∀ (fK₀ : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v))
    (fK : X → ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v))
    (fL : X → Idx → ∀ w' : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w'))
    (FU : X → ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)))),
    (∀ (x : X) (v : s), v ≠ p₀ → fK x v = fK₀ v) →
    (∀ (x : X) (k : Idx) (w' : SU), w' ≠ w₀ → fL x k w' = fL₀ k w') →
    (∀ x, fK x p₀ = TestFunction.pullback cG.toHomeomorph x.val.1) →
    (∀ x k, fL x k w₀ = TestFunction.pullback cH.toHomeomorph x.val.2) →
    (∀ x (y : ∀ v : s, GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1))),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L (m + 1) s (fL x k) v (y v) = ∏ v, FU x v (y v)) →
    (∀ (x : X) (v : s), AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK x v) (FU x v)) →
    (∀ x, ∃ v₀ : s, (∀ g, fK x v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU x v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h)) →
    (∀ x, ∃ v : s, HasVanishingConstantTerms (fK x v : FiniteLocalGL K N v → ℂ)) →
    (∀ x, ∃ w' : SU, ∀ k, HasVanishingConstantTerms (fL x k w' : FiniteLocalGL L (m + 1) w' → ℂ)) →
    (∀ x, ∃ v : s, ∀ g, fK x v g ≠ 0 → IsRegularElliptic g) →
    (∀ x, ∃ w' : SU, ∀ k g, fL x k w' g ≠ 0 → IsRegularElliptic g) →
    CyclicInductionFibreTraceData (r := m) hn p₀.1 w.1 φ θ b₀ κ σ₀ ε₀ (fun _ Q =>
      Nonempty ((presentationComponentVia Q w.1 θ).Equiv τ))

set_option maxHeartbeats 38000000 in
set_option synthInstance.maxHeartbeats 750000 in
include hPDL hPDK in
theorem cyclicInductionFibreAtSphericalLevel
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ H W) :
    CyclicInductionFibreAtSphericalLevelStatement.{uF, uE, uW, uι} K L l b m
      TH iH hiH IH eH hcH TG iG hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c
      σ ε hUnit p₀ w hw φ ψ hn σ₀ κ b₀ ε₀ τ := by
  classical
  intro hcyc hcyc₀ hφ hφ' hψbase hψ hθ hθ' hκ hker hne heig hNorm hInf hLocal hTail hMeasures
    hCompare hνK hνL bK bL aK aL haK haL hArch hbK hbL g₀ fSel cG cH X f₀ hInv hSel
    Idx _ cU fL₀ hAt₀ hCusp₀ hEll₀ hNonzero fK₀ fK fL FU hAwayK hAwayL hAtK hAtL
    hFinSum hMatch hReg hCuspK hCuspL hEllK hEllL
  let := hνK
  let := hνL
  obtain ⟨DL, completeL, CL, χL, hDL, _, hSphL, hBoundL, hStarL, hSumL⟩ :=
    generalLinearCuspidalSphericalExpansion L m hPDL TH iH hiH IH eH hcH mInfL Measure.haar SU
      ((dL).symm.isHaarMeasure_map νL)
  let := completeL
  obtain ⟨DK, CK, badK, AK, cK, χK, _, hCovK, _, hSphK, hBoundK, hStarK, hSumK⟩ :=
    generalLinearDeterminantSphericalExpansion K rK detChar hdetChar hPDK TG iG hiG IG eG hcG
      mInfK Measure.haar s ((dK).symm.isHaarMeasure_map νK)
      hInf (fun p hp => (hTail ⟨p, hp⟩).1)
  let := DK.complete
  let I := {Q : DL // ∀ w' : TailL, fixedVectors ((CL Q).ρ w'.1) (UL w'.1).toSubgroup ≠ ⊥}
  let J := {Q : FixedK DK // ∀ p : TailK, fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥}
  let inclL : I ↪ DL := ⟨Subtype.val, Subtype.val_injective⟩
  let inclK : J ↪ DK.summands :=
    ⟨fun j => j.1.1, Subtype.val_injective.comp Subtype.val_injective⟩
  obtain ⟨R, P, hInjL, hCentL, hLocL, hExcL, hSatL⟩ :=
    generalLinearIndexedLevelPresentations.{0, 0, 0} L m hPDL TH iH hiH IH eH hcH mInfL
      Measure.haar SU DL completeL hDL I inclL (fun i => CL i.1) χL hSphL
  obtain ⟨T, Q, hInjK, hCentK, hLocK, hExcK, hSatK⟩ :=
    generalLinearIndexedLevelPresentations.{0, 0, 0} K rK hPDK TG iG hiG IG eG hcG mInfK
      Measure.haar s DK.summands DK.complete DK.irreducible J inclK (fun j => CK j.1) χK hSphK
  let hGoodL (i : I) (w' : TailL) : w'.1 ∉ (P i).spectralSystem.exceptional := by
    rw [hExcL i]
    exact w'.2
  let hGoodK (j : J) (p : TailK) : p.1 ∉ (Q j).spectralSystem.exceptional := by
    rw [hExcK j]
    exact p.2
  obtain ⟨labels, χ, hSat, hLabelL, hLabelK, hBound, hStar, hχK, hTests⟩ :=
    cyclicInductionFibreSpectralLabels (m := m) σ b ε detChar hUnit s hcyc
      (fun p => (hTail p).2.1) (fun p => (hTail p).2.2) I J
      (fun i => (P i).spectralSystem) (fun j => (Q j).spectralSystem) hGoodL hGoodK χL χK
      (fun i p => hSatL i p (hGoodL i p)) (fun j p => hSatK j p (hGoodK j p)) hStarL hStarK
      (fun p h => ⟨_, fun i => hBoundL i p h⟩) (fun p h => ⟨_, fun j => hBoundK j p h⟩)
  obtain ⟨coeffL, coeffK, hNz, hSums⟩ :=
    cyclicInductionFactoredFibreSpectralWeights K L l b m hPDL hPDK
      TH iH hiH IH eH hcH TG iG hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c
      DL CL χL hSumL DK CK badK AK cK χK hSumK hCompare hνK hνL bK bL aK aL haK haL hArch hbK hbL
      p₀ w₀ cU fL₀ f₀ hAt₀ hCusp₀ hEll₀ hNonzero fK₀ fK fL
      (fun x => TestFunction.pullback cH.toHomeomorph x.val.2) FU hAwayK hAwayL hAtL
      hFinSum hMatch hReg hCuspK hCuspL hEllK hEllL
  have hP (i : I) : HasIrreducibleAdmissibleComponents (P i) := fun q => ⟨(hLocL i q).1, (hLocL i q).2.1⟩
  have hQ (j : J) : HasIrreducibleAdmissibleComponents (Q j) := fun p => ⟨(hLocK j p).1, (hLocK j p).2.1⟩
  have hκp := distinguished_determinant_weight K L l m detChar hdetChar s p₀ φ κ hNorm hLocal
  have hIntertwiner (j : J) :
      ∃ B' : Module.End ℂ ((Q j).localComponent p₀.1).Space,
        IsKappaIntertwiner (κ.comp (Units.map φ.toMonoidHom)) ((Q j).localComponent p₀.1).representation B' ∧
        ∀ f : SchwartzBruhat (FiniteLocalGL K N p₀.1),
          twistedDistribution (baseSpectralFiniteHaar K N p₀.1) ((CK j.1).ρ p₀.1)
            ((CK j.1).admissible p₀.1) (AK j.1 p₀.1).toLinearMap (baseSpectralFiniteTest K N p₀.1 f) =
            twistedDistribution μp ((Q j).localComponent p₀.1).representation (hQ j p₀.1).2 B' f := by
    let B := AK j.1 p₀.1
    let : Nontrivial ((CK j.1).V p₀.1) :=
      CharacterSeparation.nontrivial_of_isIrreducible ((CK j.1).irreducible p₀.1)
    exact baseSpectralWeightedLocalTrace K rK p₀.1 ((CK j.1).ρ p₀.1) ((CK j.1).admissible p₀.1)
      ((Q j).localComponent p₀.1) (hQ j p₀.1).2 (hLocK j p₀.1).2.2
      (κ.comp (Units.map φ.toMonoidHom)) B (linearEquiv_nonzero B) (fun g x =>
        (hCovK j.1 p₀.1 g x).trans (congrArg (fun z : Circle => (z : ℂ) • B ((CK j.1).ρ p₀.1 g x)) (hκp g)))
  choose A hA hTrK using hIntertwiner
  have hTrL (i : I) (f : SchwartzBruhat (FiniteLocalGL L (m + 1) w.1)) :=
    baseSpectralOrdinaryLocalTrace L m w.1 ((CL i.1).ρ w.1) ((CL i.1).admissible w.1)
      ((P i).localComponent w.1) (hP i w.1).2 (hLocL i w.1).2.2.some f
  refine cyclicInductionFibreOfCompletionTraces p₀.1 w hw φ ψ hn σ σ₀ κ b₀ ε₀ τ
    hcyc hcyc₀ hφ hφ' hψbase hψ hθ hθ' hκ hker hne heig g₀ μp μw fSel s I J R P T Q
    hCentL hCentK hP hQ hInjL hInjK A hA χ labels coeffL coeffK (((l + 1 : ℕ) : ℂ) * (c : ℂ)) hSat
    (fun i p => ⟨fun q => hGoodL i (tailPlaceAbove K L p q), hLabelL i p⟩)
    (fun j p => ⟨hGoodK j p, hLabelK j p⟩) hBound (fun p h => ⟨star h, fun z => hStar z p h⟩)
    ?_ hInv ?_ ?_
  · intro x U h
    choose u hOrb hEval using fun p => hTests p (h p)
    have hMatches (p : TailK) (_hp : p ∈ U) :
        AreWeightedTransferMatching emb[.inr p.1] ωloc[.inr p.1] (Δ (.inr p.1))
          (μG (.inr p.1)) (μH (.inr p.1)) (finiteSphericalTest p.1 rK (h p))
          (fun y : GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p.1)) =>
            (u p).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
              finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) y q)) := by
      have he : ωloc[.inr p.1] = (cyclicInductionPlaceCharacter detChar hUnit (.inr p.1)).comp
          GeneralLinear.determinant := MonoidHom.ext fun g =>
        cyclicInductionAdelicDetCharacter_ofPlace K N detChar hUnit (.inr p.1) g
      rw [he, (hMeasures p).1, (hMeasures p).2.1, (hMeasures p).2.2]
      exact hOrb p
    obtain ⟨α, β, hα, hβ, hEq⟩ := hSums x U h u hMatches
    refine ⟨α, β, ?_, ?_, hEq⟩
    · refine hasSum_of_pointwise_eq hα fun i => ?_
      exact congrArg₂ (· * ·) (congrArg (coeffL i * ·) (hTrL i _))
        (Finset.prod_congr rfl fun p _ => (hEval p i).symm)
    · refine hasSum_of_pointwise_eq hβ fun j => ?_
      exact congrArg₂ (· * ·) (congrArg (coeffK j * ·) ((hTrK j _).trans
        (congrArg (twistedDistribution μp ((Q j).localComponent p₀.1).representation
          (hQ j p₀.1).2 (A j)) (hAtK x))))
        (Finset.prod_congr rfl fun p _ => congrArg (fun ξ => ξ (h p)) (hχK j p).symm)
  · intro i hi
    apply hSel _ _ _
    · exact baseSpectralLocalUnitarizable L m w.1 ((CL i.1).ρ w.1) ((P i).localComponent w.1)
        (hLocL i w.1).2.2.some ((CL i.1).isUnitarizable _ _ _ _ _ _ _ _ _ _ w.1)
    · exact (P i).exists_generic_at_completion (hCentL i) w.1 (hP i w.1).1 (hP i w.1).2
    · exact hi
  · obtain ⟨z, hz, hne⟩ := hNz
    exact ⟨z, hasSum_of_pointwise_eq hz (fun i => congrArg (coeffL i * ·) (hTrL i _)), hne⟩

end Comparison

end Langlands.TraceFormula
