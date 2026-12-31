import Langlands.TraceFormula.Ordinary.OutsideSplitWeightedSum
import Langlands.TraceFormula.Ordinary.OutsideSplitEntryHecke

/-! # Weighted split principal series at one radius over a number field -/

noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2600000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa Langlands.GMFamily
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
open OutsideSplitting OutsideEstimate
universe w
open InducingKernel
open private smul_operator_zero from Langlands.TraceFormula.Ordinary.OutsideSplitVisible

variable (F : Type) [Field F] [NumberField F]
  (A : TestCompacts F (ambientGroup F)) (hA : IsMaximalCompact A.K)
  (D : DiscreteComponent.{w} F (group F)) (t : ℝ)
  (hC : HasCocharacterBasis D.data.frame) (hK : IsMaximalCompact D.A.D.K)

local notation "P₀" => (D.support t)
local notation "I₀" => testChart F A hA
local notation "du" => unipotentMeasure F A hA
local notation "dk" => compactMeasure F A hA
local notation "M₀" => AdelicGroupPoints F (group F)

include hC hK in
theorem finite_normalizedOp_at (f : A.ordinary.space) :
    {p : P₀ | ∃ x, normalizedOp F A hA f (orbitCharacter D p) x ≠ 0}.Finite := by
  let w : P₀ → ℝ → C(M₀, ℂ) := fun p x =>
    ⟨onAdeles (twist (orbitCharacter D p) x), continuous_onAdeles _⟩
  refine finite_operator_support I₀ (adelicTest A f) Measure.haar du dk (fun p x => density F * w p x)
    (leftFinite_ordinary I₀ A f (testChart_infinite F A hA))
    (rightFinite_ordinary I₀ A f (testChart_infinite F A hA)) ?_
  intro k l
  let g : D.A.D.ordinary.space :=
    ⟨torusEntry F A hA f k l, ordinary_torusEntry F A hA f D.A.D k l⟩
  apply (finite_visibleOrbits D (main_profiles D hC hK t) g).subset
  rintro p ⟨x,hx⟩
  refine ⟨x, ?_⟩
  rw [kernel_eq_integral_entryTest] at hx
  exact hx

variable (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]

/-- Supported classes at a fixed radius with nonzero action on sections for some real twist. -/
def sectionVisibleAt (f : A.normOne) : Set P₀ :=
  {p | ∃ x : ℝ, (discreteSections F A hA p.val (occurs_main D p.property) x).action dg f.val ≠ 0}

include hC hK in
theorem finite_sectionVisibleAt (f : A.normOne) : (sectionVisibleAt F A hA D t dg f).Finite := by
  obtain ⟨a, rfl⟩ := A.toNormOne_surjective f
  apply (finite_normalizedOp_at F A hA D t hC hK a).subset
  rintro p ⟨x,hx⟩
  refine ⟨x, fun hn => hx ?_⟩
  rw [show (A.toNormOne a).val = A.restrict a from rfl, discreteSections_action]
  unfold orbitCharacter at hn
  have hz : principalOp F A hA (discreteCharacter p.val (occurs_main D p.property)) x
      (discreteCharacter_unitary p.val (occurs_main D p.property)) a = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    rw [principalOp_val, hn]
    rfl
  exact smul_operator_zero _ (ambientScale F A hA dg : ℂ) hz

variable (f : A.normOne) {L : Submodule ℝ ℝ} (ν : Measure ↥(axis ⊓ Lᗮ))

/-- Weights acting on the actual section spaces over the spectral quotient. -/
abbrev RadiusSectionWeights (L : Submodule ℝ ℝ) :=
  ∀ (p : P₀) (x : ↥(axis ⊓ Lᗮ)),
    (discreteSections F A hA p.val (occurs_main D p.property) x.val).E →L[ℂ]
    (discreteSections F A hA p.val (occurs_main D p.property) x.val).E

variable (W : RadiusSectionWeights F A hA D t L) (r : D.support t → ↥(axis ⊓ Lᗮ) → ℂ)

/-- Discrete coefficient times outside coefficient times weighted induced trace. -/
def weightedAtTerm (p : P₀) (x : ↥(axis ⊓ Lᗮ)) : ℂ :=
  D.data.aDisc p.val * (r p x * weightedTrace F A hA p.val
    (occurs_main D p.property) dg f (axis ⊓ Lᗮ) (W p) x)

local notation "z₀" => weightedAtTerm F A hA D t dg f W
local notation "s₀" => Set.Finite.toFinset (finite_sectionVisibleAt F A hA D t hC hK dg f)

/-- The integral summed over all supported classes at the prescribed radius. -/
def weightedAtPairing : ℂ := ∑' p, ∫ x, z₀ r p x ∂ν

private theorem weightedAtTerm_zero {p : P₀} (hp : p ∉ s₀) : z₀ r p = 0 := by
  have hh : p ∉ sectionVisibleAt F A hA D t dg f := by simpa using hp
  funext x
  have hz : (discreteSections F A hA p.val (occurs_main D p.property) x.val).action dg f.val = 0 :=
    Classical.byContradiction fun hn => hh ⟨x.val, hn⟩
  simp only [weightedAtTerm, weightedTrace, hz, ContinuousLinearMap.comp_zero,
    operatorTrace_zero, mul_zero, Pi.zero_apply]

theorem weightedAtPairing_finite :
    weightedAtPairing F A hA D t dg f ν W r = ∑ p ∈ s₀, ∫ x, z₀ r p x ∂ν :=
  tsum_eq_sum fun p hp => by simp [weightedAtTerm_zero F A hA D t hC hK dg f W r hp]

variable [ν.IsAddHaarMeasure] {V T : Finset (FinitePlace F)} {M B : Submodule ℝ ℝ}
  (hw : ∀ p ∈ sectionVisibleAt F A hA D t dg f, ControlledWeight F A hA p.val
    (occurs_main D p.property) dg f (axis ⊓ Lᗮ) (W p))

include hw hC hK

theorem weightedAt_absolute (hr : ∀ p : P₀, AnalyticEstimate (r p)) :
    (∀ p, Integrable (z₀ r p) ν) ∧ Summable (fun p => ∫ x, ‖z₀ r p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₀ r p x) ν ∧
      (∫ x, ∑' p, z₀ r p x ∂ν) = weightedAtPairing F A hA D t dg f ν W r := by
  have hi : ∀ p, Integrable (z₀ r p) ν := by
    intro p
    by_cases hp : p ∈ s₀
    · exact (integrable_weightedTrace F A hA p.val (occurs_main D p.property) dg f _
        (W p) (hw p (by simpa using hp)) (hr p) ν).const_mul _
    · rw [weightedAtTerm_zero F A hA D t hC hK dg f W r hp]
      exact integrable_zero _ _ _
  have he (x : ↥(axis ⊓ Lᗮ)) : (∑' p, z₀ r p x) = ∑ p ∈ s₀, z₀ r p x :=
    tsum_eq_sum fun p hp => congrFun (weightedAtTerm_zero F A hA D t hC hK dg f W r hp) x
  refine ⟨hi, summable_of_ne_finset_zero (s := s₀) (fun p hp => ?_), ?_, ?_⟩
  · simp [weightedAtTerm_zero F A hA D t hC hK dg f W r hp]
  · simp_rw [he]
    exact integrable_finsetSum s₀ fun p _ => hi p
  · simp_rw [he]
    rw [integral_finsetSum s₀ (fun p _ => hi p), weightedAtPairing_finite F A hA D t hC hK]

theorem weightedAtRadius_absolute (V : Finset (FinitePlace F)) (hL : L ∈ leviSpaces roots axis) :
    let b := radiusWeight D t V L
    (∀ p, Integrable (z₀ b p) ν) ∧ Summable (fun p => ∫ x, ‖z₀ b p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₀ b p x) ν ∧
      (∫ x, ∑' p, z₀ b p x ∂ν) = weightedAtPairing F A hA D t dg f ν W b :=
  weightedAt_absolute F A hA D t hC hK dg f ν W _ hw fun p =>
    outsideAt_estimate (V := V) (orbitCharacter D p)
      (discreteCharacter_unitary p.val (occurs_main D p.property)) hL

theorem weightedAtChange_absolute (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    (hm : M ∈ leviSpaces (subsystem roots L) axis) (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    let b := changeWeight D t V T L M B
    (∀ p, Integrable (z₀ b p) ν) ∧ Summable (fun p => ∫ x, ‖z₀ b p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₀ b p x) ν ∧
      (∫ x, ∑' p, z₀ b p x ∂ν) = weightedAtPairing F A hA D t dg f ν W b :=
  weightedAt_absolute F A hA D t hC hK dg f ν W _ hw fun p =>
    changeTerm_estimate (orbitCharacter D p)
      (discreteCharacter_unitary p.val (occurs_main D p.property)) i hL hm hb

theorem weightedAtPairing_split (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis) :
    weightedAtPairing F A hA D t dg f ν W (radiusWeight D t V L) =
      ∑ M ∈ leviSpaces (subsystem roots L) axis, ∑ B ∈ leviSpaces (subsystem roots L) axis,
        weightedAtPairing F A hA D t dg f ν W (changeWeight D t V T L M B) := by
  let S := leviSpaces (subsystem roots L) axis
  let g := fun (p : P₀) M B => z₀ (changeWeight D t V T L M B) p
  have he (p : P₀) : (∫ x, z₀ (radiusWeight D t V L) p x ∂ν) =
      ∑ M ∈ S, ∑ B ∈ S, ∫ x, g p M B x ∂ν := by
    have hg : ∀ M ∈ S, ∀ B ∈ S, Integrable (g p M B) ν := fun _ hm _ hb =>
      (weightedAtChange_absolute F A hA D t hC hK dg f ν W hw i hL hm hb).1 p
    calc
      _ = ∫ x, ∑ M ∈ S, ∑ B ∈ S, g p M B x ∂ν := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [weightedAtTerm, radiusWeight]
        rw [outsideAt_split (orbitCharacter D p)
          (discreteCharacter_unitary p.val (occurs_main D p.property)) hL i]
        simp only [OutsideSplitting.convolution, Finset.sum_mul, Finset.mul_sum, g, S, weightedAtTerm,
          changeWeight, changeTerm]
      _ = _ := by
        rw [integral_finsetSum S (fun M hm => integrable_finsetSum S (hg M hm))]
        exact Finset.sum_congr rfl fun M hm => integral_finsetSum S (hg M hm)
  simp_rw [weightedAtPairing_finite F A hA D t hC hK, he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
