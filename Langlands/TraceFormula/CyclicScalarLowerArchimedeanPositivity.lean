import Langlands.TraceFormula.CyclicScalarFactoredSpectra
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Archimedean positivity on the ordinary scalar cuspidal spectrum

For a cyclic extension `L/K` of degree `l ≥ 2` unramified at the infinite places and an ordinary
scalar cuspidal summand `Q₀`, there is a matched pair of products of infinite-place convolutions
whose lower archimedean test gives, on every ordinary summand `Q`, an integrated operator with
real nonnegative trace, and on `Q₀` an operator with nonzero trace. See the paired Markdown.
-/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj BigOperators

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance lowerArchPositivityBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance lowerArchPositivityBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance lowerArchPositivityMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance lowerArchPositivityMatrixBorel {R : Type*} [CommRing R]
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

private local instance lowerArchPositivityBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance lowerArchPositivityWeilCharacterIndex :
    (characterRestrict zE).range.FiniteIndex :=
  weilScalarCharacter_finiteIndex K L r
private local instance lowerArchPositivityWeilAffine : IsAffine (W).X.left := by
  let : IsAffineHom (W).X.hom := (hGE).isAffineHom
  exact isAffine_of_isAffineHom (W).X.hom
private local instance lowerArchPositivityWeilFiniteType : LocallyOfFiniteType (W).X.hom := by
  let : Smooth (W).X.hom := (hGE).smooth
  infer_instance
private local instance lowerArchPositivityBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace
private local instance lowerArchPositivityWeilUnimodular :
    (Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant :=
  normOneHaarRightInvariant K W (hGE).smooth (hGE).connectedSpace

omit [NumberField L] in
private theorem lowerArchPositivityWeilCentral : IsCentral zE :=
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  (weilGeneralLinearScalarTorus K L r).1.1.2

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hiE" => weilScalarCharacter_injective K L r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "hcE" => lowerArchPositivityWeilCentral K L r

variable (σ : L ≃ₐ[K] L)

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

private local instance lowerArchPositivityMatrixInfiniteMeasurable (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : MeasurableSpace (InfiniteAdelicGL F k) := borel _
private local instance lowerArchPositivityMatrixInfiniteBorel (F : Type u) [Field F]
    [NumberField F] (k : ℕ) : BorelSpace (InfiniteAdelicGL F k) := ⟨rfl⟩

private local instance lowerArchPositivityBaseLC (v : Vf) :
    LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact (localGLHomeomorph K n (.inr v)).toHomeomorph.locallyCompactSpace_iff.mpr
    (LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) n)

private local instance lowerArchPositivityBaseTD (v : Vf) :
    TotallyDisconnectedSpace (PlaceGroupPoints K G (.inr v)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  let c : PlaceGroupPoints K G (.inr v) ≃ₜ* GeneralLinear n (v.adicCompletion K) :=
    localGLHomeomorph K n (.inr v)
  let : TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion K)) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) n
  exact c.toHomeomorph.symm.totallyDisconnectedSpace

private local instance lowerArchPositivityWeilLC (v : Vf) :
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

private local instance lowerArchPositivityWeilTD (v : Vf) :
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

private local instance lowerArchPositivityBaseFiniteHaar (v : Vf) : (μF v).IsHaarMeasure :=
  baseSpectralFiniteHaar_isHaar K n v
private local instance lowerArchPositivityWeilFiniteHaar (v : Vf) : (μE v).IsHaarMeasure :=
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
local notation "Fixed" => {Q : D.twisted // D.perm Q = Q}

private local instance lowerArchPositivityBaseComplete (Q : D.ordinary) : CompleteSpace Q.val :=
  D.ordinary_complete Q
private local instance lowerArchPositivityWeilComplete (Q : D.twisted) : CompleteSpace Q.val :=
  D.twisted_complete Q

section Positivity

variable (C : CyclicScalarFactoredSpectra K L r σ mF mL D) (l : ℕ)

set_option hygiene false in
local notation "bF[" A "]" => archimedeanConvolutionValue K n mF (MatchedAdelicArchimedeanConvolution.lower A)

/-- **Archimedean positivity on the ordinary spectrum.** If `L/K` is unramified at the infinite
places and cyclic of degree `l ≥ 2` with generator `σ`, and `mF`, `mL` are Haar measures, then for
every ordinary summand `Q₀` there are a matched pair `A` of products of smooth infinite-place
convolutions and an integrability proof for its lower test `bF` such that, for every ordinary
summand `Q`, the trace of the integrated operator of `bF` on the infinite factor of `C.lower Q`
is a nonnegative real number, and for `Q₀` this trace is nonzero. -/
def CyclicScalarLowerArchimedeanPositivityStatement : Prop :=
  IsUnramifiedAtInfinitePlaces K L → IsCyclicAlgebra σ l → 2 ≤ l →
  (∀ a, (mF a).IsHaarMeasure) → (∀ w, (mL w).IsHaarMeasure) →
  ∀ Q₀ : D.ordinary, ∃ A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL,
    ∃ hbF : Integrable ((bF[A] : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F,
      (∀ Q : D.ordinary, ∃ x : ℝ, 0 ≤ x ∧
        operatorTrace (E := (C.lower Q).H) (integratedIsometricAction μ∞F (C.lower Q).σ
          (C.lower Q).archNorm (C.lower Q).archMeas _ hbF) = x) ∧
      operatorTrace (E := (C.lower Q₀).H) (integratedIsometricAction μ∞F (C.lower Q₀).σ
          (C.lower Q₀).archNorm (C.lower Q₀).archMeas _ hbF) ≠ 0

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
/-- The archimedean trace detection for the infinite factor of `C.lower Q₀` gives a smooth pure
tensor `b` with nonzero trace-class operator `T₀`; the lower test is the tensor of the
`l`-fold convolution powers of `b_a^♯ ⋆ b_a`, which acts on every infinite factor as
`(T† T)^l`, `T` the integrated operator of `b` there. -/
theorem cyclicScalarLowerArchimedeanPositivity :
    CyclicScalarLowerArchimedeanPositivityStatement K L r σ mF mL D C l := by
  intro hun hσ hl hmF hmL Q₀
  let : IsUnramifiedAtInfinitePlaces K L := hun
  let : ∀ a, (mF a).IsHaarMeasure := hmF
  let : ∀ w, (mL w).IsHaarMeasure := hmL
  let : (m∞F).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n mF
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  let em := (dF).symm.toHomeomorph.toMeasurableEquiv
  have hem : MeasurePreserving em m∞F μ∞F := ⟨(dF).symm.continuous.measurable, rfl⟩
  have hint (a : InfiniteAdelicGL K n → ℂ) (ha : Integrable a m∞F) :
      Integrable (a ∘ dF) μ∞F :=
    ((measurePreserving_schemeArchimedeanCoordinates K G K n dF m∞F).integrable_comp_emb
      (dF).toHomeomorph.measurableEmbedding).2 ha
  let τ (Q : D.ordinary) := (C.lower Q).σ.comp (dF).symm.toMonoidHom
  have hτn (Q : D.ordinary) (g : InfiniteAdelicGL K n) (x : (C.lower Q).H) :
      ‖τ Q g x‖ = ‖x‖ :=
    (C.lower Q).archNorm ((dF).symm g) x
  have hτm (Q : D.ordinary) (x : (C.lower Q).H) :
      AEStronglyMeasurable (fun g => τ Q g x) m∞F :=
    ((C.lower Q).archMeas x).comp_measurePreserving hem
  let R₀ := C.lower Q₀
  obtain ⟨j, -, hj⟩ := R₀.archOccurrence
  have hcont : Continuous (fun p : InfiniteAdelicGroupPoints K G × R₀.H => R₀.σ p.1 p.2) :=
    R₀.archCont
  have hτc (x : R₀.H) : Continuous fun g => τ Q₀ g x :=
    hcont.comp ((dF).symm.continuous.prodMk continuous_const)
  have hirr : IsTopologicallyIrreducible (τ Q₀) := by
    refine ⟨R₀.archIrreducible.1, fun V hV hInv => R₀.archIrreducible.2 V hV fun g x hx => ?_⟩
    have h := hInv (dF g) x hx
    change R₀.σ ((dF).symm (dF g)) x ∈ V at h
    simpa only [(dF).symm_apply_apply] using h
  have hTrace : HasSmoothKernelTraceClass K n m∞F (τ Q₀) (hτn Q₀) (hτm Q₀) := by
    intro a ha
    rw [← schemeArchimedeanIntegratedAction_eq K G K n dF m∞F R₀.σ R₀.archNorm R₀.archMeas
      (hτm Q₀) a.val.val ha (hint _ ha)]
    exact schemeArchimedeanTraceTransport K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF K n
      (GeneralLinearGroupPoints.adelicHomeomorph K n) dF m∞F R₀.σ R₀.archNorm R₀.archMeas
      (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite K n)
      (generalLinearCuspidalArchimedeanTraceClass K r parabolicDynamic hGF Z zF hiF PUnit zIso hcF)
      R₀.archIrreducible ⟨j, hj⟩ a (hint _ ha)
  obtain ⟨lt, rt, b, hb, hbI, hclass, hne⟩ :=
    archimedeanTensorTraceDetection K n mF (τ Q₀) (hτn Q₀) (hτm Q₀) hτc hirr hTrace
      (ContinuousLinearMap.id ℂ R₀.H) Function.surjective_id
  have hT₀ne : integratedIsometricAction m∞F (τ Q₀) (hτn Q₀) (hτm Q₀) _ hbI ≠ 0 := by
    intro h
    apply hne
    rw [ContinuousLinearMap.comp_id, h, operatorTrace_zero]
  obtain ⟨A, hA, hpow⟩ := exists_matchedArchimedeanPositivePower K L n σ k mF mL hσ b
    (fun a => (hb a).2.2.1) hbI
  have hbF : Integrable ((bF[A] : InfiniteAdelicGL K n → ℂ) ∘ dF) μ∞F := hint _ hA
  have hpos (Q : D.ordinary) :
      integratedIsometricAction μ∞F (C.lower Q).σ (C.lower Q).archNorm (C.lower Q).archMeas _ hbF =
        (star (integratedIsometricAction m∞F (τ Q) (hτn Q) (hτm Q) _ hbI) *
          integratedIsometricAction m∞F (τ Q) (hτn Q) (hτm Q) _ hbI) ^ (k + 1 + 1) := by
    rw [schemeArchimedeanIntegratedAction_eq K G K n dF m∞F (C.lower Q).σ (C.lower Q).archNorm
      (C.lower Q).archMeas (hτm Q) _ hA hbF]
    exact hpow (τ Q) (hτn Q) (hτm Q)
  refine ⟨A, hbF, fun Q => ?_, ?_⟩
  · rw [hpos Q]
    exact operatorTrace_star_mul_self_pow_nonneg _ (k + 1)
  · rw [hpos Q₀]
    exact operatorTrace_star_mul_self_pow_ne_zero _ hclass hT₀ne (k + 1)

end Positivity

end Langlands.TraceFormula
