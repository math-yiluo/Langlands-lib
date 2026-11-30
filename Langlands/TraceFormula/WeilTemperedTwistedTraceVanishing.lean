import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.TwistedTemperedTraceVanishing
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.TraceFormula.CuspidalTwistedTraceVanishing
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.TraceFormula.IsotypicTrace.TwistCovariance
import Langlands.TraceFormula.WeilCuspidalSpectralTransport

/-! # Vanishing of a Weil twisted trace from a tempered local test -/

noncomputable section

universe u uF uE uW uV

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals Langlands.BaseChange Langlands.HarmonicAnalysis
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

section Local

variable {F : Type uF} [Field F] [TopologicalSpace F]
  {E : Type uE} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
  {n d : ℕ} [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H]
  [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

private theorem localTwistedTrace_eq_zero
    (σ : E ≃ₐ[F] E) (hn : 0 < n) (hd : 0 < d) (hσ : σ ^ d = 1)
    (mE : Measure (GeneralLinear n E)) [mE.IsHaarMeasure] (φ : SchwartzBruhat (GeneralLinear n E))
    (hzero : ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear n E) W) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible → IsTemperedRep ρ → ∀ A : SigmaIntertwiner σ n ρ,
        twistedDistribution mE ρ hρ A.toLinearMap φ = 0)
    (b : H ≃ₜ* GeneralLinear n E) (θ : H ≃ₜ* H)
    (hb : ∀ x, b (θ x) = entrywiseAut σ n (b x))
    (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (A : V →ₗ[ℂ] V) (hA : Function.Bijective A)
    (hcov : ∀ x w, A (ρ x w) = ρ (θ x) (A w)) :
    letI := b.symm.isHaarMeasure_map mE
    twistedDistribution (mE.map b.symm) ρ hρ A (Hecke.TestFunction.pullback b.toHomeomorph φ) = 0 := by
  let ρE : Representation ℂ (GeneralLinear n E) V := ρ.comp b.symm.toMonoidHom
  have hρE : IsAdmissible ρE := isAdmissible_comp_continuousMulEquiv ρ b.symm hρ
  have hirrE : ρE.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff ρ b.symm).2 hirr
  let AE : SigmaIntertwiner σ n ρE := Representation.Equiv.mk (LinearEquiv.ofBijective A hA) (by
    intro g
    ext1 w
    change A (ρ (b.symm g) w) = ρ (b.symm (entrywiseAut σ n g)) (A w)
    have hg : θ (b.symm g) = b.symm (entrywiseAut σ n g) := b.injective (by
      rw [hb, b.apply_symm_apply, b.apply_symm_apply])
    rw [← hg]
    exact hcov (b.symm g) w)
  exact (twistedDistribution_comp_equiv b.symm mE ρ hρ hρE A φ).symm.trans
    (twistedDistribution_eq_zero_of_tempered σ hn hd hσ mE φ hzero ρE hρE hirrE AE)

end Local

local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLᵣ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "Wᵣ" => weilGroup K L GLᵣ
set_option hygiene false in
local notation "Θ" => adelicAut K (unitGaloisAut K L GLᵣ σK)
set_option hygiene false in
local notation "μQ" => positiveRationalQuotientHaarMeasure K Wᵣ T i
set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup K Wᵣ T i

section Weil

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (σK : L ≃ₐ[K] L) (r : ℕ)
  (v : Langlands.Global.FinitePlace K)
  {F : Type uF} [Field F] [TopologicalSpace F]
  {E : Type uE} [Field E] [Algebra F E] [TopologicalSpace E]
  (σ : E ≃ₐ[F] E) (eE : LocalBaseChangeAlgebra K L (.inr v) ≃+* E)
  (heE : Continuous eE) (heE' : Continuous eE.symm)

/-- Matrix coordinates at the finite place, followed by the supplied change of coefficients. -/
def weilFinitePlaceGroupEquiv :
    PlaceGroupPoints K Wᵣ (.inr v) ≃ₜ* GeneralLinear (r + 1) E :=
  (localPointsHomeomorph K L (r + 1) (.inr v)).trans (generalLinearRingEquiv eE heE heE')

set_option hygiene false in
local notation "b" => weilFinitePlaceGroupEquiv K L r v eE heE heE'

variable [ValuativeRel E] [IsNonarchimedeanLocalField E] [IsModuleTopology F E]

set_option hygiene false in
local notation "θv" => ((b).trans (TwistedVanDijk.entrywiseContinuousAut σ (r + 1))).trans (b).symm

omit [NumberField L] in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem adelicAut_ofPlace
    (hTwist : ∀ a, eE (localGalois K L σK (.inr v) a) = σ (eE a))
    (x : PlaceGroupPoints K Wᵣ (.inr v)) :
    Θ (ofPlace K Wᵣ (.inr v) x) = ofPlace K Wᵣ (.inr v) (θv x) := by
  apply ext_atPlace K Wᵣ
  intro j
  by_cases hj : j = .inr v
  · subst j
    rw [atPlace_ofPlace_same]
    apply (b).injective
    have h := congrArg (generalLinearRingEquiv (n := r + 1) eE heE heE')
      (localPointsEquiv_atPlace_adelicAut K L σK (r + 1) (.inr v) (ofPlace K Wᵣ (.inr v) x))
    rw [atPlace_ofPlace_same] at h
    exact h.trans ((generalLinearRingEquiv_entrywiseAut eE heE heE' hTwist _).trans
      ((b).apply_symm_apply _).symm)
  · rw [adelicAut_apply, atPlace_map, atPlace_ofPlace_of_ne K Wᵣ _ j hj,
      map_one, atPlace_ofPlace_of_ne K Wᵣ _ j hj]

-- These constructions stay opaque when comparing the two ambient L² operators.
attribute [local irreducible] Global.AdelicGroupPoints.normOneSubgroup
  Global.AdelicGroupPoints.rationalNormOneSubgroup
  AdelicGroupAutomorphism.unitGaloisAut
  GroupScheme.AffineWeil.corepresentableBy GroupScheme.AffineWeil.tensorFunctor

variable [CharZero E]
  [MeasurableSpace (GeneralLinear (r + 1) E)] [BorelSpace (GeneralLinear (r + 1) E)]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive Wᵣ)
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wᵣ)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K Wᵣ)).IsMulRightInvariant]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The twisted trace is zero for a trace-class test with cuspidal range whose distinguished
finite factor kills irreducible tempered twisted traces. The global twist is the Galois
action on the actual Weil restriction. -/
theorem weilTwistedTrace_eq_zero_of_tempered
    (d : ℕ) (hd : 0 < d) (hσ : σ ^ d = 1)
    (hTwist : ∀ a, eE (localGalois K L σK (.inr v) a) = σ (eE a))
    (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
    (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm μQ μQ)
    (mE : Measure (GeneralLinear (r + 1) E)) [mE.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (r + 1) E))
    (hzero : ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (GeneralLinear (r + 1) E) W) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible → IsTemperedRep ρ → ∀ A : SigmaIntertwiner σ (r + 1) ρ,
        twistedDistribution mE ρ hρ A.toLinearMap φ = 0)
    (ν : Measure (AdelicGroupPoints K Wᵣ)) [ν.IsHaarMeasure]
    (fw : AdelicGroupPoints K Wᵣ → ℂ) (hfw : ∀ g x, fw (g * ofPlace K Wᵣ (.inr v) x) = fw g)
    (hf : Integrable (fun g => φ (b (atPlace K Wᵣ (.inr v) g)) * fw g) ν) :
    let R := haarQuotientL2IntegratedAction K Wᵣ T i hi I e hc ν _ hf
    IsTraceClass R →
    (∀ x, R x ∈ fullAEL2CuspidalSubmodule K Wᵣ hPD hG T i hi I e hc) →
    operatorTrace (R ∘L twistOperator Γ Θ hΘ μQ hΘμ) = 0 := by
  let : MeasurableSpace (PlaceGroupPoints K Wᵣ (.inr v)) := borel _
  have : BorelSpace (PlaceGroupPoints K Wᵣ (.inr v)) := ⟨rfl⟩
  have : LocallyCompactSpace (PlaceGroupPoints K Wᵣ (.inr v)) :=
    (b).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  have : TotallyDisconnectedSpace (PlaceGroupPoints K Wᵣ (.inr v)) :=
    ⟨isTotallyDisconnected_of_image (b).continuous.continuousOn (b).injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let μv := mE.map (b).symm
  let : μv.IsHaarMeasure := (b).symm.isHaarMeasure_map mE
  let J := twistOperator Γ Θ hΘ μQ hΘμ
  have hJ : ∀ a x, J (haarQuotientL2BoundedRightAction K Wᵣ T i hi I e hc a x) =
      haarQuotientL2BoundedRightAction K Wᵣ T i hi I e hc (Θ a) (J x) :=
    IsotypicTrace.twistOperator_quotientL2RightTranslate K Wᵣ T i μQ
      (haarQuotientMeasureRightInvariant K Wᵣ T i hi I e hc) Θ hΘ hΘμ
  have hcompact := (weilCuspidalSpectralTransport K L r hPD hG T i hi I e hc).1
  have hΘv := adelicAut_ofPlace K L σK r v σ eE heE heE' hTwist
  have hbθ (x : PlaceGroupPoints K Wᵣ (.inr v)) :
      b (θv x) = entrywiseAut σ (r + 1) (b x) :=
    (b).apply_symm_apply _
  have hlocal (V : Type u) [AddCommGroup V] [Module ℂ V] :=
    localTwistedTrace_eq_zero σ (Nat.succ_pos r) hd hσ mE φ hzero b θv hbθ V
  intro R hR hrange
  refine cuspidalTwistedTrace_eq_zero_of_local K Wᵣ hPD hG T i hi I e hc
    hcompact v μv ν (Θ).toMonoidHom θv hΘv J hJ
    (Hecke.TestFunction.pullback (b).toHomeomorph φ) fw hfw hf hlocal hR hrange

end Weil

end Langlands.TraceFormula
