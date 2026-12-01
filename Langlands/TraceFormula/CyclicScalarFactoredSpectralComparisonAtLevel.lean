import Langlands.TraceFormula.CyclicScalarFactoredSpectra
import Langlands.TraceFormula.UnramifiedUnitConcordanceAtLevel

/-! # The scalar cuspidal spectral comparisons at a prescribed finite level

`Langlands.TraceFormula.CyclicScalarCuspidalSpectralComparison` and
`Langlands.TraceFormula.CyclicScalarFactoredSpectra` compare the ordinary and twisted
cuspidal expansions at every finite level containing some level `s ⊇ s₀` that they do not
name. This module states and proves the same comparisons at a prescribed level `s`, under the
hypothesis that `L/K` is unramified at every finite place outside `s`. The proofs are those of
the Library comparisons, with the level supplied by `unitConcordanceOutsideLevel_of_unramified`.
See the paired Markdown.
-/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance levelSpectralBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance levelSpectralBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance levelSpectralMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance levelSpectralMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "zE" => weilGeneralLinearScalarMap K L r
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "hGF" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option hygiene false in
local notation "hGE" => cyclicWeilGroup_isConnectedReductive K L r

private local instance levelSpectralBaseCharacterIndex : (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance levelSpectralWeilCharacterIndex : (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance levelSpectralWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance levelSpectralWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance levelSpectralBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance levelSpectralWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem levelSpectralWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => levelSpectralWeilCentral K L r
set_option hygiene false in
local notation "SF" => fullAEL2CuspidalSubmodule K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "SE" => fullAEL2CuspidalSubmodule K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE
set_option hygiene false in
local notation "πF" => fullAEL2CuspidalBoundedRightAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "πE" => fullAEL2CuspidalBoundedRightAction K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE

variable (σ : L ≃ₐ[K] L)

set_option hygiene false in
local notation "α" => unitGaloisAut K L G σ
set_option hygiene false in
local notation "Θ" => adelicAut K α
set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup K W Z zE
set_option hygiene false in
local notation "mQ" => positiveRationalQuotientHaarMeasure K W Z zE

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K
set_option hygiene false in
local notation "UF" => baseSpectralIntegralSubgroup K n
set_option hygiene false in
local notation "UE" => weilSpectralIntegralSubgroup K L n
set_option hygiene false in
local notation "μF" => baseSpectralFiniteHaar K n
set_option hygiene false in
local notation "μE" => weilSpectralFiniteHaar K L n
set_option hygiene false in
local notation "dF" => GeneralLinearGroupPoints.infiniteHomeomorph K n
set_option hygiene false in
local notation "dE" => cyclicWeilInfiniteHomeomorph K L r
set_option hygiene false in
local notation "θ" => fun v : Vf => placeAut K α (.inr v)
set_option hygiene false in
local notation "θInf" => infiniteAut K α

private local instance levelSpectralMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance levelSpectralMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance levelSpectralBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance levelSpectralBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance levelSpectralWeilLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localPointsHomeomorph K L n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (generalLinear_locallyCompactSpace_of_finite Fv Ev n)

private local instance levelSpectralWeilTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) := by
  let Fv := v.adicCompletion K
  let Ev := LocalBaseChangeAlgebra K L (.inr v)
  let : Algebra Fv Ev := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let : IsModuleTopology Fv Ev := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : Module.Finite Fv Ev := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K W (.inr v) ≃ₜ* GeneralLinear n Ev :=
    localPointsHomeomorph K L n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n Ev) :=
    generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance levelSpectralBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance levelSpectralWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
  weilSpectralFiniteHaar_isHaar K L n v

variable (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  (D : CyclicScalarCuspidalSpectra K L r σ)

set_option hygiene false in
local notation "m∞F" => infiniteAdelicProductHaar K n mF
set_option hygiene false in
local notation "m∞E" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ∞F" => (m∞F).map (dF).symm
set_option hygiene false in
local notation "μ∞E" => (m∞E).map (dE).symm
set_option hygiene false in
local notation "νF" => (Measure.haar : Measure (AdelicGroupPoints K G))
set_option hygiene false in
local notation "νE" => (Measure.haar : Measure (AdelicGroupPoints K W))
set_option hygiene false in
local notation "J" => twistOperator Γ Θ D.hΘ mQ D.hΘμ
set_option hygiene false in
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance levelSpectralBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance levelSpectralWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q


section Comparison

attribute [local instance] Classical.decEq

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D)
  (s : Finset Vf) (l : ℕ) (A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL)

set_option hygiene false in
local notation "RG" => haarQuotientL2IntegratedAction K G Z zF hiF PUnit zIso hcF Measure.haar
set_option hygiene false in
local notation "RW" => haarQuotientL2IntegratedAction K W Z zE hiE PUnit zIso hcE Measure.haar

/-- **The cuspidal spectral comparison at a prescribed level.** If `L/K` is unramified at every
finite place outside `s`, then, with the finite Haar measures normalized on the integral
subgroups, one positive constant `c` compares the convergent ordinary and fixed-index twisted
cuspidal expansions of matched test functions at every finite level containing `s`. -/
def CyclicScalarCuspidalSpectralComparisonAtLevelStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
  IsCyclicAlgebra σ l → (∀ a, (mF a).IsHaarMeasure) → (∀ w, (mL w).IsHaarMeasure) →
  (∀ p : Vf, p ∉ s → ∀ q : FinitePlacesAbove L p, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
  ∃ H : CyclicLocalHaarData K L n,
    (∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
      H.upper (.inr p) = finiteWeilProductHaar K L n p) ∧
    (∀ a : InfinitePlace K, H.base (.inl a) = mF a ∧ H.upper (.inl a) = A.mWeil a) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (t : Finset Vf), s ⊆ t →
      ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
        let f : AdelicGroupPoints K G → ℂ := fun x =>
          test K n t (archimedeanTensorTest K n (fun a => (A.lower a).value))
            P.lower (GeneralLinearGroupPoints.adelicHomeomorph K n x)
        let φ : AdelicGroupPoints K W → ℂ := fun x =>
          test L n (numberFieldExceptionalPreimage (L := L) t)
            (archimedeanTensorTest L n (fun w => (A.upper w).value))
            P.upper (cyclicWeilAdelicHomeomorph K L r x)
        ∃ (hφ : Integrable φ Measure.haar) (hf : Integrable f Measure.haar),
          let R := fullAEL2CuspidalIntegratedAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
            Measure.haar f hf
          let B := (SE).orthogonalProjectionOnto ∘L (RW φ hφ ∘L J) ∘L (SE).subtypeL
          let RF := fun Q : D.ordinary => Q.val.orthogonalProjectionOnto ∘L R ∘L Q.val.subtypeL
          let RE := fun Q : D.twisted => Q.val.orthogonalProjectionOnto ∘L B ∘L Q.val.subtypeL
          (∀ Q : D.ordinary, IsTraceClass (E := Q.val) (RF Q)) ∧
          (∀ Q : D.twisted, IsTraceClass (E := Q.val) (RE Q)) ∧
          HasSum (fun Q : D.ordinary => operatorTrace (E := Q.val) (RF Q)) (operatorTrace (RG f hf)) ∧
          HasSum (fun Q : Fixed => operatorTrace (E := Q.1.val) (RE Q.1))
            (operatorTrace (RW φ hφ ∘L J)) ∧
          operatorTrace (RW φ hφ ∘L J) = (c : ℂ) * operatorTrace (RG f hf)

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
/-- The proof of `cyclicScalarCuspidalSpectralComparison`, with the unit concordance outside `s`
given by `unitConcordanceOutsideLevel_of_unramified` instead of an enlarged level. -/
theorem cyclicScalarCuspidalSpectralComparisonAtLevel :
    CyclicScalarCuspidalSpectralComparisonAtLevelStatement K L r σ mF mL D s l A := by
  intro hGM hTF hσ hmF hmL hs
  let : IsAffine (W).X.left := levelSpectralWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := levelSpectralWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := levelSpectralWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    levelSpectralWeilUnimodular K L r
  let _ : ∀ Q : D.ordinary, CompleteSpace Q.val := D.ordinary_complete
  let _ : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hfix : zE ≫ (α).asIso.hom = zE := (weilGeneralLinearScalarTorus K L r).2 σ
  have hunit := unitConcordanceOutsideLevel_of_unramified K L r σ l hσ s hs
  obtain ⟨H, hInf, hFin⟩ := cyclicTraceLocalHaar K L n mF A.mWeil hmF A.mWeil_haar
  have hvol : CyclicFiniteHaarNormalization K L r H := by
    intro v
    rw [(hFin v).1, (hFin v).2]
    exact ⟨finiteIntegralHaar_self K n v, finiteWeilProductHaar_self K L n v⟩
  obtain ⟨c, hc, hcomp⟩ := @uniformMatchedConvolutionAcrossLevels K L _ _ _ _ _ _ r s σ l mF mL A H
    hGM hTF hσ hunit hvol hInf hmL parabolicDynamic hGF hGE Z zF hiF _ zE hiE _ PUnit _ zIso hcF hcE
    _ _ rfl hfix D.hΘ D.hΘμ
  refine ⟨H, hFin, hInf, c, hc, ?_⟩
  intro t ht P f φ
  obtain ⟨hφ, hf, htcE, htcF, hrE, hrF, heq⟩ := hcomp t ht P
  have hOrd := (groupSchemeTwistedCuspidalSpectralExpansion K G parabolicDynamic hGF Z zF hiF
    PUnit zIso hcF Measure.haar f hf htcF hrF).1.2.2 D.ordinary D.ordinary_sum
  have hTw := (groupSchemeTwistedCuspidalSpectralExpansion K W parabolicDynamic hGE Z zE hiE
    PUnit zIso hcE Measure.haar φ hφ htcE hrE).2 Θ D.hΘ D.hΘμ
  obtain ⟨hCE, -, hTE⟩ := hTw.2.2 D.twisted
    (fun P hP => (D.twisted_irreducible P hP).2.2.1) D.twisted_sum D.perm D.perm_spec
  exact ⟨hφ, hf, hOrd.1, hCE, hOrd.2.2, hTE, heq⟩

set_option hygiene false in
local notation "bF" => archimedeanConvolutionValue K n mF A.lower
set_option hygiene false in
local notation "bE" => archimedeanConvolutionValue L n mL A.upper

/-- **The factored comparison at a prescribed level.** If `L/K` is unramified at every finite
place outside `s`, the ordinary and twisted sums for one matched test array at any finite level
`t ⊇ s` are sums of products of the fixed archimedean and local factors of `C`, and the twisted
sum is `c` times the ordinary sum for one positive constant `c` independent of `t` and of the
tests. -/
def CyclicScalarFactoredSpectralComparisonAtLevelStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u} →
  IsCyclicAlgebra σ l → (∀ a, (mF a).IsHaarMeasure) → (∀ w, (mL w).IsHaarMeasure) →
  (∀ p : Vf, p ∉ s → ∀ q : FinitePlacesAbove L p, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
  ∃ (hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))))
    (hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))))
    (hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F)
    (hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E),
    ∃ H : CyclicLocalHaarData K L n,
      (∀ p : Vf, H.base (.inr p) = finiteIntegralHaar K n p ∧
        H.upper (.inr p) = finiteWeilProductHaar K L n p) ∧
      (∀ a : InfinitePlace K, H.base (.inl a) = mF a ∧ H.upper (.inl a) = A.mWeil a) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (t : Finset Vf), s ⊆ t →
        ∀ P : CyclicMatchedFiniteTests K L r σ l H t,
          let f₀ := fun p : t => baseSpectralFiniteTest K n p.1 (P.lower p)
          let φ₀ := fun p : t =>
            weilSpectralFiniteTest K L r p.1 (finiteWeilLocalTensorTest K L n t P.upper p)
          let weightF := fun Q : D.ordinary =>
            let R := C.lower Q
            let B := integratedIsometricAction μ∞F R.σ R.archNorm R.archMeas _ hbF
            let u := t ∪ R.exceptional
            let f : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K G (.inr p.1)) :=
              padRestrictedFiniteTests K UF hUF f₀
            (R.scale : ℂ) * operatorTrace (E := R.H) B *
              ∏ p : u, Character.distribution (μF p.1) (R.ρ p.1) (R.admissible p.1) (f p)
          let weightE := fun Q : Fixed =>
            let R := C.upper Q
            let T := C.twist Q
            let B := integratedIsometricAction μ∞E R.σ R.archNorm R.archMeas _ hbE
            let u := t ∪ T.exceptional
            let φ : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K W (.inr p.1)) :=
              padRestrictedFiniteTests K UE hUE φ₀
            T.scale * operatorTrace (E := R.H) (B ∘L T.AInf) *
              ∏ p : u, twistedDistribution (μE p.1) (R.ρ p.1) (R.admissible p.1) (T.A p.1).toLinearMap (φ p)
          ∃ X Y : ℂ, HasSum weightF X ∧ HasSum weightE Y ∧ Y = (c : ℂ) * X

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
set_option maxHeartbeats 11000000 in
/-- The proof of `cyclicScalarFactoredSpectralComparison`, applied to
`cyclicScalarCuspidalSpectralComparisonAtLevel` instead of the comparison at an unnamed level. -/
theorem cyclicScalarFactoredSpectralComparisonAtLevel :
    CyclicScalarFactoredSpectralComparisonAtLevelStatement K L r σ mF mL D C s l A := by
  intro hGM hTF hσ hmF hmL hs
  let : IsAffine (W).X.left := levelSpectralWeilAffine K L r
  let : LocallyOfFiniteType (W).X.hom := levelSpectralWeilFiniteType K L r
  let : (characterRestrict zE).range.FiniteIndex := levelSpectralWeilCharacterIndex K L r
  let : (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
    levelSpectralWeilUnimodular K L r
  let : ∀ v : Vf, TotallyDisconnectedSpace (PlaceGroupPoints K W (.inr v)) :=
    levelSpectralWeilTD K L r
  let : ∀ p : Vf, (μE p).IsHaarMeasure := levelSpectralWeilFiniteHaar K L r
  let : ∀ Q : D.twisted, CompleteSpace Q.val := D.twisted_complete
  let : ∀ a, (mF a).IsHaarMeasure := hmF
  let : ∀ a, (mL a).IsHaarMeasure := hmL
  let : (m∞F).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n mF
  let : (m∞E).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar L n mL
  have hbF : Integrable ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F :=
    ((measurePreserving_schemeArchimedeanCoordinates K G K n dF m∞F).integrable_comp_emb
      (dF).toHomeomorph.measurableEmbedding).2
      ((bF).continuous.integrable_of_hasCompactSupport (bF).hasCompactSupport)
  have hbE : Integrable ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) μ∞E :=
    ((measurePreserving_schemeArchimedeanCoordinates K W L n dE m∞E).integrable_comp_emb
      (dE).toHomeomorph.measurableEmbedding).2
      ((bE).continuous.integrable_of_hasCompactSupport (bE).hasCompactSupport)
  let kF := archimedeanSmoothTensor (fun a => (A.lower a).value) (fun a => (A.lower a).value_smooth)
  let kE := archimedeanSmoothTensor (fun a => (A.upper a).value) (fun a => (A.upper a).value_smooth)
  have hBF (Q : D.ordinary) :
      IsTraceClass (integratedIsometricAction μ∞F (C.lower Q).σ (C.lower Q).archNorm
        (C.lower Q).archMeas _ hbF) := by
    let R := C.lower Q
    obtain ⟨j, -, hj⟩ := R.archOccurrence
    exact schemeArchimedeanTraceTransport K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF K n
      (GeneralLinearGroupPoints.adelicHomeomorph K n) dF m∞F R.σ R.archNorm R.archMeas
      (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite K n)
      (generalLinearCuspidalArchimedeanTraceClass K r parabolicDynamic hGF Z zF hiF PUnit zIso hcF)
      R.archIrreducible ⟨j, hj⟩ kF hbF
  have hBE (Q : Fixed) :
      IsTraceClass (integratedIsometricAction μ∞E (C.upper Q).σ (C.upper Q).archNorm
        (C.upper Q).archMeas _ hbE) := by
    let R := C.upper Q
    obtain ⟨j, -, hj⟩ := R.archOccurrence
    exact schemeArchimedeanTraceTransport K W parabolicDynamic hGE Z zE hiE PUnit zIso hcE L n
      (cyclicWeilAdelicHomeomorph K L r) dE m∞E R.σ R.archNorm R.archMeas
      (cyclicWeilAdelicHomeomorph_ofInfinite K L r)
      (weilGeneralLinearCuspidalArchimedeanTraceClass K r L parabolicDynamic hGE Z zE hiE PUnit zIso hcE)
      R.archIrreducible ⟨j, hj⟩ kE hbE
  let hUF : ∀ p, IsCompact (UF p : Set (PlaceGroupPoints K G (.inr p))) :=
    isCompact_glIntegralSubgroup K n
  let hUE : ∀ p, IsCompact (UE p : Set (PlaceGroupPoints K W (.inr p))) :=
    isCompact_localIntegralSubgroup K L n
  obtain ⟨H, hFin, hInf, c, hc, hcomp⟩ :=
    cyclicScalarCuspidalSpectralComparisonAtLevel K L r σ mF mL D s l A hGM hTF hσ hmF hmL hs
  refine ⟨hUF, hUE, hbF, hbE, H, hFin, hInf, c, hc, ?_⟩
  intro t ht P f₀ φ₀ weightF weightE
  obtain ⟨hφ, hf, hRF, hRE, hSumF, hSumE, hEqual⟩ := hcomp t ht P
  refine ⟨_, _, ?_, ?_, hEqual⟩
  · refine hSumF.congr_fun fun Q => ?_
    symm
    let R := C.lower Q
    let u := t ∪ R.exceptional
    let f : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K G (.inr p.1)) :=
      padRestrictedFiniteTests K UF hUF f₀
    have heq := (restrictedSpectralTest_pad K UF hUF (s := t) (t := u) Finset.subset_union_left
      ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) f₀).trans
      (baseRestrictedSpectralTest K t n bF P.lower).symm
    have hfp : Integrable (restrictedSpectralTest K u UF ((bF : InfiniteAdelicGL K n → ℂ) ∘ dF) f) νF :=
      heq.symm ▸ hf
    have hR : Q.val.orthogonalProjectionOnto ∘L
        fullAEL2CuspidalIntegratedAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF νF _ hfp ∘L
          Q.val.subtypeL =
        Q.val.orthogonalProjectionOnto ∘L
          fullAEL2CuspidalIntegratedAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF νF _ hf ∘L
            Q.val.subtypeL := by
      congr 3
    exact (congrArg (operatorTrace (E := Q.val)) hR.symm).trans
      (R.trace_eq u Finset.subset_union_right _ hbF (hBF Q) f hfp (by simpa only [hR] using hRF Q))
  · refine hSumE.congr_fun fun Q => ?_
    symm
    let R := C.upper Q
    let T := C.twist Q
    let u := t ∪ T.exceptional
    let φ : ∀ p : u, SchwartzBruhat (PlaceGroupPoints K W (.inr p.1)) :=
      padRestrictedFiniteTests K UE hUE φ₀
    have heq := (restrictedSpectralTest_pad K UE hUE (s := t) (t := u) Finset.subset_union_left
      ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) φ₀).trans
      (cyclicRestrictedSpectralTest K t L r bE P.upper).symm
    have hφp : Integrable (restrictedSpectralTest K u UE ((bE : InfiniteAdelicGL L n → ℂ) ∘ dE) φ) νE :=
      heq.symm ▸ hφ
    have hR : haarQuotientL2IntegratedAction K W Z zE hiE PUnit zIso hcE νE _ hφp =
        haarQuotientL2IntegratedAction K W Z zE hiE PUnit zIso hcE νE _ hφ := by
      congr 1
    rw [← hR]
    exact T.trace_eq u Finset.subset_union_right _ hbE (hBE Q) φ hφp (by simpa only [hR] using hRE Q.1)

end Comparison

end Langlands.TraceFormula
