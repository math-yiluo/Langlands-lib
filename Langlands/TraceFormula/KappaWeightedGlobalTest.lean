import Langlands.Global.FiniteAdelicGL.BasicNeighbourhood
import Langlands.Automorphic.GeneralLinearFullAEL2CuspidalCompactnessProof
import Langlands.TraceFormula.CuspidalCharacterTwistedTraceVanishing
import Langlands.TraceFormula.KappaWeightedGlobalHelpers
import Langlands.TraceFormula.WeightedSingleOrbitTrace
import Langlands.TraceFormula.WeightMultiplication
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalTest

/-!
# Detection by a weighted global test on the general linear group

See `KappaWeightedGlobalTest.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj CompactlySupported NumberField Pointwise

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Langlands.JacquetLanglands

universe u

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme _ _

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement _ _

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Tensor

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

private theorem archimedeanFiniteTensor_continuous (c : InfiniteAdelicGL K n → ℂ)
    (hc : Continuous c) (b : CompactFiniteGLTest K n) :
    Continuous (archimedeanFiniteTensor K n c b) :=
  (hc.comp (AdelicGL.infinite K n).continuous).mul
    (b.val.continuous.comp (AdelicGL.finite K n).continuous)

private theorem archimedeanFiniteTensor_hasCompactSupport (c : InfiniteAdelicGL K n → ℂ)
    (hc : HasCompactSupport c) (b : CompactFiniteGLTest K n) :
    HasCompactSupport (archimedeanFiniteTensor K n c b) := by
  let split := (AdelicGL.split K n).toHomeomorph
  have h := split.isCompact_preimage.mpr (hc.prod b.property)
  refine h.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ ?_)
  · intro g hg
    obtain ⟨hArch, hf⟩ := mul_ne_zero_iff.mp hg
    exact ⟨subset_tsupport _ hArch, subset_tsupport _ hf⟩
  · exact ((isClosed_tsupport _).prod (isClosed_tsupport _)).preimage split.continuous

private def compactAdelicTensor (c : InfiniteAdelicGL K n → ℂ) (hc : Continuous c)
    (hcc : HasCompactSupport c) (b : CompactFiniteGLTest K n) :
    C_c(AdelicGroupPoints K GLG, ℂ) :=
  let e := GeneralLinearGroupPoints.adelicHomeomorph K n
  ⟨⟨archimedeanFiniteTensor K n c b ∘ e,
    (archimedeanFiniteTensor_continuous K n c hc b).comp e.continuous⟩,
    (archimedeanFiniteTensor_hasCompactSupport K n c hcc b).comp_homeomorph e.toHomeomorph⟩

private theorem finiteTest_factor_ne_zero
    (S : Finset (Langlands.Global.FinitePlace K))
    (F : ∀ v : Langlands.Global.FinitePlace K, SchwartzBruhat (FiniteLocalGL K n v))
    (y : FiniteAdelicGL K n) (hy : (GlobalizationTensor.finiteTest K n S F).val y ≠ 0)
    (v : Langlands.Global.FinitePlace K) (hv : v ∈ S) :
    F v (FiniteAdelicGL.localProjection K n v y) ≠ 0 := by
  rw [GlobalizationTensor.finiteTest_apply] at hy
  exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hy).1) ⟨v, hv⟩ (Finset.mem_univ _)

end Tensor

section Global

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

set_option hygiene false in
local notation "Gv" v => PlaceGroupPoints K GLG (.inr v)

set_option hygiene false in
local notation "AdelicPoints" => AdelicGroupPoints K GLG

set_option hygiene false in
local notation "NormOne" => normOneSubgroup K GLG

set_option hygiene false in
local notation "RationalNormOne" => rationalNormOneSubgroup K GLG

set_option maxHeartbeats 5000000 in
private theorem weightedTrace_detects
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLG)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLG)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure NormOne).IsMulRightInvariant]
    (ω : AdelicPoints →* Circle) (hωc : Continuous ω)
    (hωΓ : ∀ g ∈ positiveRationalSubgroup K GLG T i, ω g = 1)
    (v₀ v₂ : Langlands.Global.FinitePlace K)
    [MeasurableSpace (Gv v₀)] [BorelSpace (Gv v₀)]
    [LocallyCompactSpace (Gv v₀)] [TotallyDisconnectedSpace (Gv v₀)]
    (r₀ : RationalNormOne)
    (hω₀ : ∀ c ∈ twistedCentralizer (MonoidHom.id NormOne) (r₀ : NormOne),
      ω.comp (normOneSubgroup K GLG).subtype c = 1)
    (d₀ : TwistedGeometricMeasures RationalNormOne (MonoidHom.id NormOne) (r₀ : NormOne)
      Measure.haar)
    (f₁ f₂ f : C_c(AdelicPoints, ℂ))
    (hconv : (fun g : AdelicPoints =>
      ∫ y, f₁ y * f₂ (y⁻¹ * g) ∂(Measure.haar : Measure AdelicPoints)) = (f : AdelicPoints → ℂ))
    (hHS₁ : ∀ h₁ : Integrable f₁ Measure.haar,
      IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K GLG hPD hG T i hi I e hc Measure.haar f₁ h₁))
    (hHS₂ : ∀ h₂ : Integrable f₂ Measure.haar,
      IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K GLG hPD hG T i hi I e hc Measure.haar f₂ h₂))
    (hrad₂ : ∀ (P : ProperRationalParabolic GLG) (x y : AdelicPoints),
      ∫ a, f₂ (x * (a : AdelicPoints) * y) ∂properParabolicHaarMeasure K GLG hPD hG P = 0)
    (hrad : ∀ (P : ProperRationalParabolic GLG) (x y : AdelicPoints),
      ∫ a, f (x * (a : AdelicPoints) * y) ∂properParabolicHaarMeasure K GLG hPD hG P = 0)
    (hell : ∀ g ∈ tsupport (f : AdelicPoints → ℂ),
      IsRegularElliptic (GlobalizationTensor.finiteComponent K (r + 1) v₂
        (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1) g)))
    (hIso : ∀ q : RationalNormOne,
      (∃ x : NormOne, normOnePositiveAverage K GLG T i
        (normalizedPositiveHaarMeasure K GLG T i hi I e hc) f (x⁻¹ * (q : NormOne) * x) ≠ 0) →
      IsTwistedConjugate RationalNormOne (MonoidHom.id NormOne) (q : NormOne) (r₀ : NormOne))
    (hO : weightedOrbitalIntegral (ω.comp (normOneSubgroup K GLG).subtype) (r₀ : NormOne) hω₀ d₀.orbital
      (normOnePositiveAverage K GLG T i (normalizedPositiveHaarMeasure K GLG T i hi I e hc) f) ≠ 0)
    (dv : Measure (Gv v₀)) [dv.IsHaarMeasure]
    (fv : SchwartzBruhat (Gv v₀)) (fw : AdelicPoints → ℂ)
    (hfw : ∀ g y, fw (g * ofPlace K GLG (.inr v₀) y) = fw g)
    (hfactor : (f : AdelicPoints → ℂ) = fun g => fv (atPlace K GLG (.inr v₀) g) * fw g)
    (hωv : ∃ J : OpenSubgroup (Gv v₀), ∀ y ∈ J, ω (ofPlace K GLG (.inr v₀) y) = 1)
    (hlocal : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Gv v₀) V) (hπ : IsAdmissible π), π.IsIrreducible →
      ∀ A : V →ₗ[ℂ] V, Function.Bijective A →
        (∀ y w, A (π y w) = ((ω⁻¹ : AdelicPoints →* Circle)
          (ofPlace K GLG (.inr v₀) y) : ℂ) • π y (A w)) →
        BaseChange.twistedDistribution dv π hπ A fv = 0) : False := by
  let dA : Measure AdelicPoints := Measure.haar
  let ρ := normalizedPositiveHaarMeasure K GLG T i hi I e hc
  let ω' := ω.comp (normOneSubgroup K GLG).subtype
  let ωQ := weightOnQuotient K GLG T i ω hωΓ
  let M := weightMultiplication K GLG T i ω hωc hωΓ
  have hSingle := generalLinearWeightedSingleOrbitTrace K (r + 1) hPD hG T i hi I e hc ω hωc hωΓ
    ωQ (weightOnQuotient_mk K GLG T i ω hωΓ) M (coeFn_weightMultiplication K GLG T i ω hωc hωΓ)
    f₁ f₂ hHS₁ hHS₂ hrad₂ v₂ (by rw [hconv]; exact hell) r₀ hω₀ d₀ (by
      intro q hq
      obtain ⟨x, hx⟩ := hq
      apply hIso q
      refine ⟨x, ?_⟩
      let a := fun p : intrinsicSubgroup K T => positivePointMap K GLG T i p * ↑(x⁻¹ * (q : NormOne) * x)
      have heq : (∫ p, (∫ y, f₁ y * f₂ (y⁻¹ * a p) ∂dA) ∂ρ) = ∫ p, f (a p) ∂ρ :=
        integral_congr_ae (Filter.Eventually.of_forall fun p => congrFun hconv (a p))
      change (∫ p, f (a p) ∂ρ) ≠ 0
      rwa [← heq])
  let traceConclusion (a : AdelicPoints → ℂ) : Prop :=
    ∃ hf : Integrable a dA,
      IsTraceClass ((haarQuotientL2IntegratedAction K GLG T i hi I e hc dA a hf).comp M) ∧
      (weightedOrbitalIntegral ω' (r₀ : NormOne) hω₀ d₀.orbital
        (normOnePositiveAverage K GLG T i ρ a) ≠ 0 → d₀.rational Set.univ ≠ ⊤) ∧
      operatorTrace ((haarQuotientL2IntegratedAction K GLG T i hi I e hc dA a hf).comp M) =
        ((d₀.rational Set.univ).toReal : ℂ) *
          weightedOrbitalIntegral ω' (r₀ : NormOne) hω₀ d₀.orbital (normOnePositiveAverage K GLG T i ρ a)
  have hSingle' : traceConclusion (fun g => ∫ y, f₁ y * f₂ (y⁻¹ * g) ∂dA) := hSingle
  rw [hconv] at hSingle'
  obtain ⟨hf, hTC, hfin, htrace⟩ := hSingle'
  let R := haarQuotientL2IntegratedAction K GLG T i hi I e hc dA f hf
  have htrne : operatorTrace (R.comp M) ≠ 0 := by
    rw [show operatorTrace (R.comp M) = _ from htrace]
    have hr : d₀.rational Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr d₀.rational_compatible.nonzero
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hr, hfin hO⟩)) hO
  have hRTC : IsTraceClass R := by
    let N := weightMultiplication K GLG T i ω⁻¹ (continuous_inv_weight K GLG ω hωc)
      (inv_trivial K GLG T i ω hωΓ)
    have h := isTraceClass_precomp (R.comp M) N hTC
    rwa [ContinuousLinearMap.comp_assoc, weightMultiplication_comp_inv K GLG T i ω hωc hωΓ,
      ContinuousLinearMap.comp_id] at h
  have hrange := groupSchemeCuspidalImage K GLG hPD hG T i hi I e hc f hf hrad
  have hff : Integrable (fun g => fv (atPlace K GLG (.inr v₀) g) * fw g) dA := hfactor ▸ hf
  have hR : haarQuotientL2IntegratedAction K GLG T i hi I e hc dA _ hff = R := by
    ext1 φ
    rw [haarQuotientL2IntegratedAction_apply, show R φ = _ from
      haarQuotientL2IntegratedAction_apply K GLG T i hi I e hc dA f hf φ]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun a =>
      congrArg (fun z : ℂ => z • _) (congrFun hfactor a).symm
  have hωinv : ∃ J : OpenSubgroup (Gv v₀), ∀ y ∈ J,
      (ω⁻¹ : AdelicPoints →* Circle) (ofPlace K GLG (.inr v₀) y) = 1 := by
    obtain ⟨J, hJ⟩ := hωv
    exact ⟨J, fun y hy => by rw [MonoidHom.inv_apply, hJ y hy, inv_one]⟩
  have hvan := cuspidalCharacterTwistedTrace_eq_zero_of_local K GLG hPD hG T i hi I e hc
    (generalLinearFullAEL2CuspidalCompactness K (r + 1) hPD hG T i hi I e hc) v₀ dv dA ω⁻¹ hωinv M
    (weightMultiplication_rightAction K GLG T i hi I e hc ω hωc hωΓ) fv fw hfw hff hlocal
  simp only [hR] at hvan
  exact htrne (hvan hRTC hrange)

end Global

section PositiveRank

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Gv" v => PlaceGroupPoints K GLG (.inr v)

set_option maxHeartbeats 15000000 in
/-- A rational point regular elliptic at an auxiliary place can be detected by the weighted
trace formula. The two prescribed finite factors have nonzero weighted orbital integrals,
the second is cuspidal, and the weight is trivial on the adelic centralizer. Vanishing of
all the corresponding irreducible character-twisted traces of the first factor is impossible. -/
theorem weightedGlobalDetection_false
    (hn : 0 < n) (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLG)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLG)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K GLG)).IsMulRightInvariant]
    [∀ v : Langlands.Global.FinitePlace K, T2Space (FiniteLocalGL K n v)]
    [∀ v : Langlands.Global.FinitePlace K, LocallyCompactSpace (FiniteLocalGL K n v)]
    [∀ v : Langlands.Global.FinitePlace K, TotallyDisconnectedSpace (FiniteLocalGL K n v)]
    [∀ v : Langlands.Global.FinitePlace K, MeasurableSpace (Gv v)]
    [∀ v : Langlands.Global.FinitePlace K, BorelSpace (Gv v)]
    (ω : AdelicGroupPoints K GLG →* Circle) (hωc : Continuous ω)
    (hωΓ : ∀ g ∈ positiveRationalSubgroup K GLG T i, ω g = 1)
    (v₀ v₁ v₂ : Langlands.Global.FinitePlace K) (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    [LocallyCompactSpace (Gv v₀)] [TotallyDisconnectedSpace (Gv v₀)]
    (q₀ : RationalGroupPoints K GLG)
    (hRE : IsRegularElliptic (FiniteAdelicGL.localProjection K n v₂
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n
        (AdelicGroupPoints.rational K GLG q₀)))))
    (hω₀ : ∀ g, Commute g (AdelicGroupPoints.rational K GLG q₀) → ω g = 1)
    (Φ₀ : SchwartzBruhat (FiniteLocalGL K n v₀))
    (Φ₁ : SchwartzBruhat (FiniteLocalGL K n v₁))
    (hcusp : BaseChange.HasVanishingConstantTerms (Φ₁ : FiniteLocalGL K n v₁ → ℂ))
    (hloc₀ : ∃ h, WeightedLocalOrbitalNonvanishingAt K GLG v₀ (ω.comp (ofPlace K GLG (.inr v₀)))
      (atPlace K GLG (.inr v₀) (AdelicGroupPoints.rational K GLG q₀)) h
      (fun y => Φ₀ (localMatrixHomeomorph K n v₀ y)))
    (hloc₁ : ∃ h, WeightedLocalOrbitalNonvanishingAt K GLG v₁ (ω.comp (ofPlace K GLG (.inr v₁)))
      (atPlace K GLG (.inr v₁) (AdelicGroupPoints.rational K GLG q₀)) h
      (fun y => Φ₁ (localMatrixHomeomorph K n v₁ y)))
    (dv : Measure (Gv v₀)) [dv.IsHaarMeasure]
    (hωv : ∃ J : OpenSubgroup (Gv v₀), ∀ y ∈ J, ω (ofPlace K GLG (.inr v₀) y) = 1)
    (hlocal : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Gv v₀) V) (hπ : IsAdmissible π), π.IsIrreducible →
      ∀ A : V →ₗ[ℂ] V, Function.Bijective A →
        (∀ y w, A (π y w) = ((ω⁻¹ : AdelicGroupPoints K GLG →* Circle)
          (ofPlace K GLG (.inr v₀) y) : ℂ) • π y (A w)) →
        BaseChange.twistedDistribution dv π hπ A
          (Hecke.TestFunction.pullback (localMatrixHomeomorph K n v₀).toHomeomorph Φ₀) = 0) :
    False := by
  classical
  cases n with
  | zero => exact (Nat.not_lt_zero 0 hn).elim
  | succ r =>
    let n := r + 1
    let E := GeneralLinearGroupPoints.adelicHomeomorph K n
    let H := normOneSubgroup K GLG
    let RG := rationalNormOneSubgroup K GLG
    let r₀ : RG := ⟨rationalNormOne K GLG q₀, q₀, rfl⟩
    let g₀ := E ((r₀ : H) : AdelicGroupPoints K GLG)
    let gArch := AdelicGL.infinite K n g₀
    let gf := AdelicGL.finite K n g₀
    let xv (v : Langlands.Global.FinitePlace K) := FiniteAdelicGL.localProjection K n v gf
    let x₀ := GeneralLinearGroupPoints.rationalEquiv K n q₀
    have hxv (v : Langlands.Global.FinitePlace K) : xv v =
        Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) x₀ := by
      change FiniteAdelicGL.localProjection K n v
        (AdelicGL.finite K n (E (AdelicGroupPoints.rational K GLG q₀))) = _
      rw [GeneralLinearGroupPoints.adelicHomeomorph_rational, localProjection_finite_rational]
    have hRE₀ : IsRegularElliptic (xv v₂) := hRE
    have hRS : IsRegularSemisimple x₀ :=
      isRegularSemisimple_of_map x₀ ((hxv v₂) ▸ hRE₀).isRegularSemisimple
    let ω' := ω.comp H.subtype
    have hω' : ∀ c ∈ twistedCentralizer (MonoidHom.id H) (r₀ : H), ω' c = 1 := by
      intro c h
      rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at h
      exact hω₀ c ((show Commute c (r₀ : H) from h).map H.subtype)
    have hclosed := (generalLinearNormOne_compact_closed K n v₂ r₀ hRE).2
    obtain ⟨V, hVo, hrV, hV⟩ := exists_isOpen_re_pos_of_isClosed_orbit ω'
      (hωc.comp continuous_subtype_val) (r₀ : H) hω' hclosed
    -- Choose a product neighbourhood whose norm-one projection preserves positivity of the weight.
    let W := (normOneFactor K GLG T i hi I e ∘ E.symm) ⁻¹' V
    have hWo : IsOpen W := hVo.preimage ((continuous_normOneFactor K GLG T i hi I e).comp E.symm.continuous)
    have hgW : g₀ ∈ W := by
      change normOneFactor K GLG T i hi I e (E.symm (E ((r₀ : H) : AdelicGroupPoints K GLG))) ∈ V
      rw [E.symm_apply_apply]
      have heq : normOneFactor K GLG T i hi I e ((r₀ : H) : AdelicGroupPoints K GLG) = (r₀ : H) := by
        apply Subtype.ext
        simp only [normOneFactor_val, positiveFactor_normOne, map_one, inv_one, one_mul]
      rwa [heq]
    let split := AdelicGL.split K n
    have hWs : IsOpen (split.symm ⁻¹' W) := hWo.preimage split.symm.continuous
    have hgs : (gArch, gf) ∈ split.symm ⁻¹' W := by
      change split.symm (split g₀) ∈ W
      rwa [split.symm_apply_apply]
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hWs.mem_nhds hgs)
    obtain ⟨UArch, hUA, hUArcho, hgArch⟩ := mem_nhds_iff.mp hA
    obtain ⟨Uf, hUB, hUfo, hgf⟩ := mem_nhds_iff.mp hB
    have hprod := (Set.prod_mono hUA hUB).trans hAB
    obtain ⟨V₁, hV₁, V₂, hV₂, hmul⟩ := exists_nhds_mul_subset gArch UArch (hUArcho.mem_nhds hgArch)
    obtain ⟨α, hα, hαpos, hαsupp⟩ := exists_nonneg_kernel_pos_subset K n 1 V₁ hV₁
    obtain ⟨α', hα', hα'pos, hα'supp⟩ := exists_nonneg_kernel_pos_subset K n gArch V₂ hV₂
    let CArch := tsupport (fun z => α.val.val z) * tsupport (fun z => α'.val.val z)
    have hCArch : CArch ⊆ UArch := by
      rintro z ⟨a, ha, b, hb, rfl⟩
      exact hmul a (hαsupp ha) b (hα'supp hb)
    obtain ⟨S', U, hU, hint, hUf⟩ := FiniteAdelicGL.exists_basic_nhds K n Uf hUfo gf hgf
    let S := insert v₀ (insert v₁ (insert v₂ S'))
    have h0S : v₀ ∈ S := by simp [S]
    have h1S : v₁ ∈ S := by simp [S]
    have h2S : v₂ ∈ S := by simp [S]
    have hS'S : S' ⊆ S := fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem hv))
    let Uloc (v : Langlands.Global.FinitePlace K) : Set (FiniteLocalGL K n v) :=
      if v ∈ S' then U v else FiniteAdelicGL.localIntegral K n v
    have hUloc (v : Langlands.Global.FinitePlace K) : IsOpen (Uloc v) ∧ xv v ∈ Uloc v := by
      by_cases h : v ∈ S'
      · simpa only [Uloc, ite_eq_left h] using hU v h
      · simp only [Uloc, ite_eq_right h]
        exact ⟨(FiniteAdelicGL.localIntegral K n v).isOpen, hint v h⟩
    let Uell (v : Langlands.Global.FinitePlace K) : Set (FiniteLocalGL K n v) :=
      {x | v = v₂ → IsRegularElliptic x}
    have hUell (v : Langlands.Global.FinitePlace K) : IsOpen (Uell v) ∧ xv v ∈ Uell v := by
      by_cases hv : v = v₂
      · subst v
        simpa only [Uell, Set.mem_ofPred_eq, true_implies] using
          And.intro (regularEllipticSet_isOpen_nonempty v₂ r).1 hRE₀
      · have heq : Uell v = Set.univ := Set.eq_univ_of_forall (fun _ h => (hv h).elim)
        rw [heq]
        exact ⟨isOpen_univ, Set.mem_univ _⟩
    have hB (v : Langlands.Global.FinitePlace K) : ∃ B : Set (FiniteLocalGL K n v),
        IsCompact B ∧ IsClopen B ∧ xv v ∈ B ∧ B ⊆ Uloc v ∩ Uell v :=
      exists_isCompact_isClopen_mem_subset ((hUloc v).1.inter (hUell v).1)
        ⟨(hUloc v).2, (hUell v).2⟩
    choose B hBc hBcl hxB hBU using hB
    let bump (v : Langlands.Global.FinitePlace K) : SchwartzBruhat (FiniteLocalGL K n v) :=
      Hecke.TestFunction.characteristic (hBcl v) (hBc v)
    let Fc := Function.update (Function.update bump v₀ Φ₀) v₁ Φ₁
    have hFc₀ : Fc v₀ = Φ₀ := by simp [Fc, h01]
    have hFc₁ : Fc v₁ = Φ₁ := by simp [Fc]
    have hFc₂ : Fc v₂ = bump v₂ := by simp [Fc, Ne.symm h02, Ne.symm h12]
    let bc := GlobalizationTensor.finiteTest K n S Fc
    -- Fix a compact region and isolate the rational orbit using the factor at `v₂`.
    let Ω := (E.trans split).toHomeomorph ⁻¹' (CArch ×ˢ tsupport (bc.val : FiniteAdelicGL K n → ℂ))
    have hΩ : IsCompact Ω := (E.trans split).toHomeomorph.isCompact_preimage.mpr
      ((α.property.mul α'.property).prod bc.property)
    have hcB : tsupport (bc.val : FiniteAdelicGL K n → ℂ) ⊆
        (FiniteAdelicGL.localProjection K n v₂) ⁻¹' B v₂ := by
      refine closure_minimal (fun y hy => ?_) ((hBcl v₂).isClosed.preimage
        (FiniteAdelicGL.localProjection K n v₂).continuous)
      have hz := finiteTest_factor_ne_zero K n S Fc y hy v₂ h2S
      rw [hFc₂] at hz
      exact (characteristic_ne_zero_iff (hBcl v₂) (hBc v₂) _).mp hz
    obtain ⟨C, hCc, hCcoord, hCavg⟩ := positiveAverageOrbitSupport K GLG T i hi I e Ω hΩ
    have hcoord (v : Langlands.Global.FinitePlace K) (y z : AdelicGroupPoints K GLG)
        (h : atPlace K GLG (.inr v) y = atPlace K GLG (.inr v) z) :
        GlobalizationTensor.finiteComponent K n v (E y) =
          GlobalizationTensor.finiteComponent K n v (E z) := by
      rw [GlobalizationTensor.finiteComponent_adelicHomeomorph,
        GlobalizationTensor.finiteComponent_adelicHomeomorph, h]
    have hellC : ∀ z ∈ C, IsRegularElliptic (GlobalizationTensor.finiteComponent K n v₂ (E z)) := by
      intro z hz
      obtain ⟨y, hy, h⟩ := hCcoord z hz
      rw [← hcoord v₂ y z (h v₂)]
      have hyf : AdelicGL.finite K n (E y) ∈ tsupport (bc.val : FiniteAdelicGL K n → ℂ) := hy.2
      exact ((hBU v₂ (hcB hyf)).2) rfl
    obtain ⟨B', hB'c, hB'cl, hxB', hB'B, hiso⟩ := ordinaryOrbitIsolation K n v₂ C hCc hellC q₀ hRS
      (B v₂) (hBcl v₂).isOpen ((hxv v₂) ▸ hxB v₂)
    have hxcut : xv v₂ ∈ B' := (hxv v₂).symm ▸ hxB'
    let cut : SchwartzBruhat (FiniteLocalGL K n v₂) := Hecke.TestFunction.characteristic hB'cl hB'c
    let F := Function.update Fc v₂ cut
    let Fpos := Function.update bump v₂ cut
    have hF₀ : F v₀ = Φ₀ := by simpa only [F, Function.update_of_ne h02] using hFc₀
    have hF₁ : F v₁ = Φ₁ := by simpa only [F, Function.update_of_ne h12] using hFc₁
    have hF₂ : F v₂ = cut := Function.update_self _ _ _
    have hFpos₀ : Fpos v₀ = bump v₀ := Function.update_of_ne h02 _ _
    have hFpos₁ : Fpos v₁ = bump v₁ := Function.update_of_ne h12 _ _
    have hFpos₂ : Fpos v₂ = cut := Function.update_self _ _ _
    let b := GlobalizationTensor.finiteTest K n S F
    let bpos := GlobalizationTensor.finiteTest K n S Fpos
    obtain ⟨J, hJc, hJb⟩ := CompactFiniteGLTest.exists_compactOpen_leftInvariant K n b
    let dA : Measure (AdelicGroupPoints K GLG) := Measure.haar
    let : MeasurableSpace (AdelicGL K n) := borel _
    let : BorelSpace (AdelicGL K n) := ⟨rfl⟩
    have : (dA.map E).IsHaarMeasure := E.isHaarMeasure_map dA
    let c := archConvolution K n (dA.map E) J α α'
    obtain ⟨hcc, hcs⟩ := archConvolution_continuous_compact K n (dA.map E) J hJc α α'
    let f₁ := compactAdelicTensor K n (ArchimedeanGL.kernelToContinuousMap K n α)
      (ArchimedeanGL.kernelToContinuousMap K n α).continuous α.property
      (CompactFiniteGLTest.subgroupIndicator K n J hJc)
    let f₂ := compactAdelicTensor K n (ArchimedeanGL.kernelToContinuousMap K n α')
      (ArchimedeanGL.kernelToContinuousMap K n α').continuous α'.property b
    let f := compactAdelicTensor K n c hcc hcs b
    let fpos := compactAdelicTensor K n c hcc hcs bpos
    have hfconv : (fun g : AdelicGroupPoints K GLG => ∫ y, f₁ y * f₂ (y⁻¹ * g) ∂dA) =
        (f : AdelicGroupPoints K GLG → ℂ) := by
      funext g
      exact convolution_adelicTestTensor_eq K n dA J hJc b hJb α α' g
    have hfnz (g : AdelicGroupPoints K GLG) (hg : f g ≠ 0) := mul_ne_zero_iff.mp
      (show c (AdelicGL.infinite K n (E g)) * b.val (AdelicGL.finite K n (E g)) ≠ 0 from hg)
    have hbcut (y : FiniteAdelicGL K n) (hy : b.val y ≠ 0) :
        FiniteAdelicGL.localProjection K n v₂ y ∈ B' := by
      have hz := finiteTest_factor_ne_zero K n S F y hy v₂ h2S
      rw [hF₂] at hz
      exact (characteristic_ne_zero_iff hB'cl hB'c _).mp hz
    have hbsub : Function.support (b.val : FiniteAdelicGL K n → ℂ) ⊆
        Function.support (bc.val : FiniteAdelicGL K n → ℂ) := by
      intro y hy
      have hy' : b.val y ≠ 0 := hy
      rw [GlobalizationTensor.finiteTest_apply] at hy'
      change bc.val y ≠ 0
      rw [GlobalizationTensor.finiteTest_apply]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ => ?_) (mul_ne_zero_iff.mp hy').2
      by_cases hw : w.val = v₂
      · rw [hw, hFc₂]
        exact (characteristic_ne_zero_iff (hBcl v₂) (hBc v₂) _).mpr (hB'B (hbcut y hy))
      · have h := finiteTest_factor_ne_zero K n S F y hy w.val w.property
        simpa only [F, Function.update_of_ne hw] using h
    have hfΩ : Function.support (f : AdelicGroupPoints K GLG → ℂ) ⊆ Ω := by
      intro g hg
      exact ⟨archConvolution_mem_of_ne_zero K n (dA.map E) J α α' _ (hfnz g hg).1,
        subset_tsupport _ (hbsub (hfnz g hg).2)⟩
    let ρ := normalizedPositiveHaarMeasure K GLG T i hi I e hc
    let fOne := normOnePositiveAverage K GLG T i ρ f
    have hAvg := (hCavg ρ f hfΩ).1
    have hIso := hiso fOne (fun z hz => (hAvg z hz).1) (by
      intro z hz
      obtain ⟨-, y, hy, h⟩ := hAvg z hz
      change GlobalizationTensor.finiteComponent K n v₂ (E z) ∈ B'
      rw [← hcoord v₂ y z (h v₂)]
      exact hbcut _ (hfnz y hy).2)
    have hell : ∀ g ∈ tsupport (f : AdelicGroupPoints K GLG → ℂ),
        IsRegularElliptic (GlobalizationTensor.finiteComponent K n v₂ (E g)) := by
      intro g hg
      have hsub : tsupport (f : AdelicGroupPoints K GLG → ℂ) ⊆
          (GlobalizationTensor.finiteComponent K n v₂ ∘ E) ⁻¹' B' :=
        closure_minimal (fun y hy => hbcut _ (hfnz y hy).2)
          (hB'cl.isClosed.preimage ((GlobalizationTensor.finiteComponent K n v₂).continuous.comp E.continuous))
      exact ((hBU v₂ (hB'B (hsub hg))).2) rfl
    -- The convolution has nonzero weighted orbital integral.
    have hcomm := generalLinearRegularCentralizerCommutative K n v₂ r₀ hRE
    obtain ⟨d₀⟩ := nonempty_twistedGeometricMeasures_of_commutative (Γ := RG)
      (θ := MonoidHom.id H) (δ := (r₀ : H)) (μG := (Measure.haar : Measure H))
      (isDiscrete_rationalNormOneSubgroup K GLG) continuous_id hcomm
    let := d₀.rightInvariant
    let := d₀.finiteOnCompacts
    let := d₀.openPos
    have hint₀ : ∀ φ : H → ℂ, Continuous φ → HasCompactSupport φ →
        Integrable (twistedOrbitFunction (MonoidHom.id H) (r₀ : H) φ) d₀.orbital :=
      (generalLinearEllipticCentralizer K n v₂ r₀ hRE d₀.centralizer d₀.orbital
        d₀.rational d₀.orbital_compatible d₀.rational_compatible).2
    have hFposnn (v) (x : FiniteLocalGL K n v) : IsNonnegReal (Fpos v x) := by
      by_cases hv : v = v₂
      · subst v
        rw [hFpos₂]
        exact isNonnegReal_characteristic _ _ _
      · rw [show Fpos v = bump v from Function.update_of_ne hv _ _]
        exact isNonnegReal_characteristic _ _ _
    have hbposnn (y : FiniteAdelicGL K n) : IsNonnegReal (bpos.val y) := by
      rw [GlobalizationTensor.finiteTest_apply]
      exact (isNonnegReal_prod _ _ (fun v _ => hFposnn v.val _)).mul (isNonnegReal_indicator _ _)
    have hfposnn (g : AdelicGroupPoints K GLG) : IsNonnegReal (fpos g) :=
      (isNonnegReal_archConvolution K n (dA.map E) J α α' hα hα' _).mul (hbposnn _)
    have hFposmem (y : FiniteAdelicGL K n) (hy : bpos.val y ≠ 0) (v) (hv : v ∈ S) :
        FiniteAdelicGL.localProjection K n v y ∈ B v := by
      have hz := finiteTest_factor_ne_zero K n S Fpos y hy v hv
      by_cases hv' : v = v₂
      · subst v
        rw [hFpos₂] at hz
        exact hB'B ((characteristic_ne_zero_iff hB'cl hB'c _).mp hz)
      · rw [show Fpos v = bump v from Function.update_of_ne hv' _ _] at hz
        exact (characteristic_ne_zero_iff (hBcl v) (hBc v) _).mp hz
    have hfposV (g : AdelicGroupPoints K GLG) (hg : fpos g ≠ 0) :
        normOneFactor K GLG T i hi I e g ∈ V := by
      obtain ⟨hArch, hfin⟩ := mul_ne_zero_iff.mp (show c (AdelicGL.infinite K n (E g)) *
        bpos.val (AdelicGL.finite K n (E g)) ≠ 0 from hg)
      have hArch' := hCArch (archConvolution_mem_of_ne_zero K n (dA.map E) J α α' _ hArch)
      let y := AdelicGL.finite K n (E g)
      have hyprod : GlobalizationTensor.awayCharacteristic K n S
          ((FiniteAdelicGL.splitAtPlaces K n (· ∈ S) y).2) ≠ 0 := by
        rw [GlobalizationTensor.finiteTest_apply] at hfin
        exact (mul_ne_zero_iff.mp hfin).2
      have hyaway : (FiniteAdelicGL.splitAtPlaces K n (· ∈ S) y).2 ∈
          FiniteAdelicGL.awayIntegral K n (· ∈ S) := by
        by_contra hn
        exact hyprod (Set.indicator_of_notMem hn _)
      have hyint (v) (hv : v ∉ S) : FiniteAdelicGL.localProjection K n v y ∈
          FiniteAdelicGL.localIntegral K n v :=
        (FiniteAdelicGL.mem_awayIntegral K n (· ∈ S) _).mp hyaway ⟨v, hv⟩
      have hyU : y ∈ Uf := hUf y (fun v hv => by
        have hm := (hBU v (hFposmem y hfin v (hS'S hv))).1
        simpa only [Uloc, ite_eq_left hv] using hm) (fun v hv => by
        by_cases hw : v ∈ S
        · have hm := (hBU v (hFposmem y hfin v hw)).1
          simp only [Uloc, ite_eq_right hv] at hm
          exact hm
        · exact hyint v hw)
      have hm := hprod (Set.mk_mem_prod hArch' hyU)
      change split.symm (split (E g)) ∈ W at hm
      rw [split.symm_apply_apply] at hm
      change normOneFactor K GLG T i hi I e (E.symm (E g)) ∈ V at hm
      rwa [E.symm_apply_apply] at hm
    have hbposg : bpos.val gf = 1 := by
      rw [GlobalizationTensor.finiteTest_apply]
      have hprod1 : (∏ v : S, Fpos v (xv v)) = 1 := by
        apply Finset.prod_eq_one
        intro v _
        by_cases hv : v.val = v₂
        · rw [hv, hFpos₂]
          exact characteristic_eq_one _ _ hxcut
        · rw [show Fpos v.val = bump v.val from Function.update_of_ne hv _ _]
          exact characteristic_eq_one _ _ (hxB v.val)
      have haway : (FiniteAdelicGL.splitAtPlaces K n (· ∈ S) gf).2 ∈
          FiniteAdelicGL.awayIntegral K n (· ∈ S) := by
        rw [FiniteAdelicGL.mem_awayIntegral]
        intro v
        exact hint v.val (fun hv => v.property (hS'S hv))
      rw [hprod1, GlobalizationTensor.awayCharacteristic_of_mem K n S haway, one_mul]
    have hfposg : 0 < (fpos ((r₀ : H) : AdelicGroupPoints K GLG)).re := by
      change 0 < (c gArch * bpos.val gf).re
      rw [hbposg, mul_one]
      exact archConvolution_re_pos K n (dA.map E) J hJc α α' hα hα' gArch hαpos hα'pos
    let w := twoPlaceExterior K n S F c v₀ v₁
    have hweq : twoPlaceExterior K n S Fpos c v₀ v₁ = w := by
      funext g
      have hp : (∏ v ∈ (S.erase v₀).erase v₁,
          Fpos v (GlobalizationTensor.finiteComponent K n v (E g))) =
          ∏ v ∈ (S.erase v₀).erase v₁, F v (GlobalizationTensor.finiteComponent K n v (E g)) := by
        apply Finset.prod_congr rfl
        intro v hv
        simp only [Finset.mem_erase] at hv
        by_cases h : v = v₂
        · subst v
          rw [hF₂, hFpos₂]
        · simp [F, Fpos, Fc, h, hv.1, hv.2.1]
      simpa only [w, twoPlaceExterior] using
        congrArg (fun z => c (AdelicGL.infinite K n (E g)) *
          (z * GlobalizationTensor.awayCharacteristic K n S
            (GlobalizationTensor.awayComponent K n S (E g)))) hp
    have hft := archimedeanFiniteTensor_eq_twoPlaceTensor K n S F c v₀ v₁ h0S h1S h01
    change (f : AdelicGroupPoints K GLG → ℂ) = _ at hft
    rw [hF₀, hF₁] at hft
    have hfpost := archimedeanFiniteTensor_eq_twoPlaceTensor K n S Fpos c v₀ v₁ h0S h1S h01
    change (fpos : AdelicGroupPoints K GLG → ℂ) = _ at hfpost
    rw [hFpos₀, hFpos₁, hweq] at hfpost
    have hloc (v : Langlands.Global.FinitePlace K) (t : (Gv v) → ℂ)
        (ht : ∃ h, WeightedLocalOrbitalNonvanishingAt K GLG v (ω.comp (ofPlace K GLG (.inr v)))
          (atPlace K GLG (.inr v) (AdelicGroupPoints.rational K GLG q₀)) h t) :
        WeightedLocalOrbitalNonvanishingAt K GLG v (localWeight K GLG T i hi I e hc v ω')
          (normOneFinitePlaceProjection K GLG v (r₀ : H))
          (localWeight_trivial K GLG T i hi I e hc v ω' (r₀ : H) hω') t := by
      let x := normOneFinitePlaceProjection K GLG v (r₀ : H)
      have htransport (χ : (Gv v) →* Circle) (heq : χ = ω.comp (ofPlace K GLG (.inr v)))
          (h : ∀ y ∈ twistedCentralizer (MonoidHom.id (Gv v)) x, χ y = 1) :
          WeightedLocalOrbitalNonvanishingAt K GLG v χ x h t := by
        subst χ
        obtain ⟨_, hloc⟩ := ht
        exact hloc
      exact htransport _ (localWeight_eq_comp_ofPlace K GLG T i hi I e hc v ω hωΓ) _
    have hO : weightedOrbitalIntegral ω' (r₀ : H) hω' d₀.orbital fOne ≠ 0 := by
      change weightedOrbitalIntegral ω' (r₀ : H) hω' d₀.orbital (normOnePositiveAverage K GLG T i ρ f) ≠ 0
      rw [hft]
      refine weightedTwoPlaceTensor_orbitalIntegral_ne_zero K GLG T i hi I e hc v₀ v₁ h01
        (r₀ : H) ω' hω' hcomm
        (fun y => Φ₀ (localMatrixHomeomorph K n v₀ y))
        (fun y => bump v₀ (localMatrixHomeomorph K n v₀ y))
        (fun y => Φ₁ (localMatrixHomeomorph K n v₁ y))
        (fun y => bump v₁ (localMatrixHomeomorph K n v₁ y)) w
        (twoPlaceExterior_mul_finitePlacePointInclusion K n S F c v₀ v₁ v₀ h0S (Or.inl rfl))
        (twoPlaceExterior_mul_finitePlacePointInclusion K n S F c v₀ v₁ v₁ h1S (Or.inr rfl))
        (hloc v₀ _ hloc₀) (hloc v₁ _ hloc₁) ?_ d₀.centralizer d₀.orbital d₀.orbital_compatible
      intro dC _ _ _ dO hcomp
      rw [← hfpost]
      refine (weightedOrbitalIntegral_ne_zero_iff_of_isCompatible ω' (r₀ : H) hω' Measure.haar
        d₀.orbital_compatible hcomp _).mp ?_
      exact weightedNormOnePositiveAverage_orbitalIntegral_ne_zero K GLG T i hi I e hc ω'
        (hωc.comp continuous_subtype_val) (r₀ : H) hω' V hV fpos hfposnn hfposV hfposg
        d₀.centralizer d₀.orbital d₀.orbital_compatible hint₀
    -- The local cuspidal factor supplies the radical conditions for both tests.
    have hHS := generalLinearTensorCuspidalHilbertSchmidt_of_pos K n (Nat.succ_pos r) hPD hG T i hi I e hc
    have hrad₂ := generalLinearRadicalIntegralVanishing K n hPD hG v₁
      (adelicTestTensor K n α' b)
      (archimedeanFiniteTensor_continuous K n _ (ArchimedeanGL.kernelToContinuousMap K n α').continuous b)
      (archimedeanFiniteTensor_hasCompactSupport K n _ α'.property b)
      (fun p q hpq hp hq => GlobalizationTensor.adelicTestTensor_finiteTest_twoBlock_vanishing K n
        S F α' v₁ h1S (by rwa [hF₁]) p q hpq hp hq)
    have hrad := generalLinearRadicalIntegralVanishing K n hPD hG v₁
      (archimedeanFiniteTensor K n c b) (archimedeanFiniteTensor_continuous K n c hcc b)
      (archimedeanFiniteTensor_hasCompactSupport K n c hcs b)
      (fun p q hpq hp hq => archimedeanFiniteTensor_twoBlock_vanishing K n S F c v₁ h1S
        (by rwa [hF₁]) p q hpq hp hq)
    let fv := Hecke.TestFunction.pullback (localMatrixHomeomorph K n v₀).toHomeomorph Φ₀
    let fw (g : AdelicGroupPoints K GLG) := Φ₁ (localMatrixHomeomorph K n v₁ (atPlace K GLG (.inr v₁) g)) * w g
    have hfw (g : AdelicGroupPoints K GLG) (y : Gv v₀) : fw (g * ofPlace K GLG (.inr v₀) y) = fw g := by
      rw [← GlobalizationTensor.finitePlacePointInclusion_eq_ofPlace]
      unfold fw w
      rw [atPlace_mul_finitePlacePointInclusion_of_ne K GLG (Ne.symm h01),
        twoPlaceExterior_mul_finitePlacePointInclusion K n S F c v₀ v₁ v₀ h0S (Or.inl rfl)]
    have hfactor : (f : AdelicGroupPoints K GLG → ℂ) = fun g => fv (atPlace K GLG (.inr v₀) g) * fw g := hft
    exact weightedTrace_detects K r hPD hG T i hi I e hc ω hωc hωΓ v₀ v₂ r₀ hω' d₀ f₁ f₂ f hfconv
      (hHS α (CompactFiniteGLTest.subgroupIndicator K n J hJc)) (hHS α' b) hrad₂ hrad hell hIso hO
      dv fv fw hfw hfactor hωv hlocal

end PositiveRank

end Langlands.TraceFormula
