import Langlands.TraceFormula.GeneralLinearWeightedTensorSimpleTraceFormula

/-!
# Ordinary simple trace formula for smooth adelic tensors

The trivial character specializes the weighted tensor formula to an ordinary geometric
expansion. The resulting operator is trace class and has cuspidal range.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.JacquetLanglands Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

attribute [local instance] generalLinearSimpleTraceIsAffine generalLinearSimpleTraceSmooth

/-- The weighted geometric expansion for the trivial character is the ordinary expansion. -/
theorem SimpleWeightedGeometricExpansion.to_ordinary {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {R : Subgroup G} {mG : Measure G} {f : G → ℂ} {t : ℂ} {k : ℕ} {r : Fin k → R}
    (h : SimpleWeightedGeometricExpansion R 1 mG f t r) :
    SimpleTraceGeometricExpansion R (MonoidHom.id G) mG f t r := by
  intro _ _ _ _ μC _ _ _ νC νD hC hD
  obtain ⟨hvol, hint, htrace⟩ := h μC νC νD hC hD
  refine ⟨hvol, hint, htrace.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  classical
  have hOne : ∀ c ∈ twistedCentralizer (MonoidHom.id G) (r j : G),
      (1 : G →* Circle) c = 1 := fun _ _ => rfl
  rw [dite_eq_left hOne]
  congr 1
  unfold weightedOrbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [weightedOrbitFunction_mk, twistedOrbitFunction_mk]
    simp

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ GLₙ)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F GLₙ)).IsMulRightInvariant]

local notation "A" => AdelicGroupPoints F GLₙ
local notation "G₁" => normOneSubgroup F GLₙ
local notation "Γ" => rationalNormOneSubgroup F GLₙ
local notation "Q" => PositiveRationalQuotient F GLₙ T i
local notation "ν" => positiveRationalQuotientHaarMeasure F GLₙ T i
local notation "μ" => (Measure.haar : Measure A)
local notation "S" => fullAEL2CuspidalSubmodule F GLₙ hPD hG T i hi I e hc
local notation "R" => haarQuotientL2IntegratedAction F GLₙ T i hi I e hc μ
local notation "tensor" => pullbackCompactAdelicTensor F n
  (ContinuousMulEquiv.toHomeomorph (GeneralLinearGroupPoints.adelicHomeomorph F n))
local notation "average" => globalizationNormOneAverage F GLₙ T i hi I e hc

/-- For a smooth compact tensor in positive rank, the radical vanishing and the regular
elliptic support at a finite place give the ordinary trace expansion and cuspidal range. -/
def GeneralLinearOrdinaryTensorSimpleTraceFormulaStatement : Prop :=
  ∀ (_hn : 0 < n) (a : ArchimedeanGL.SmoothCompactKernel F n) (b : CompactFiniteGLTest F n)
    (_hrad : ∀ (a' : ArchimedeanGL.SmoothCompactKernel F n)
        (P : ProperRationalParabolic GLₙ) (x y : A),
      ∫ z, tensor a' b (x * (z : A) * y) ∂properParabolicHaarMeasure F GLₙ hPD hG P = 0)
    (v : Langlands.Global.FinitePlace F)
    (_hell : ∀ y ∈ tsupport b.val, IsRegularElliptic (FiniteAdelicGL.localProjection F n v y)),
    let f := tensor a b
    ∃ hf : Integrable f μ,
      IsTraceClass (R f hf) ∧ (∀ x, R f hf x ∈ S) ∧
      GeneralLinearGeometricExpansionAt F n v (average f) (fun r =>
        SimpleTraceGeometricExpansion Γ (MonoidHom.id G₁) Measure.haar (average f)
          (operatorTrace (R f hf)) r)

theorem generalLinearOrdinaryTensorSimpleTraceFormula :
    GeneralLinearOrdinaryTensorSimpleTraceFormulaStatement F n hPD hG T i hi I e hc := by
  intro hn a b hrad v hell
  obtain ⟨hf, htc, hCuspidal, _, hexp⟩ :=
    generalLinearWeightedTensorSimpleTraceFormula F n hPD hG T i hi I e hc hn
      1 continuous_const (fun _ _ => rfl) (fun _ => 1) (fun _ => by simp)
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 ν))
      (fun x => Filter.Eventually.of_forall fun _ => by simp) a b hrad v hell
  refine ⟨hf, htc, hCuspidal, ?_⟩
  obtain ⟨k, r, hdistinct, hEll, hcover, h⟩ := hexp
  refine ⟨k, r, hdistinct, hEll, hcover, ?_⟩
  apply SimpleWeightedGeometricExpansion.to_ordinary
  rw [MonoidHom.one_comp, ContinuousLinearMap.comp_id] at h
  exact @h

end Langlands.TraceFormula
