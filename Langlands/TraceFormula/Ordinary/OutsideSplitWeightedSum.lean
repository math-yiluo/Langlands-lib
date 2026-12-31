import Langlands.TraceFormula.Ordinary.OutsideSplitWeighted
import Langlands.TraceFormula.Ordinary.OutsideSplitVisible
import Langlands.Analysis.OperatorTraceProof

/-! # Absolute convergence and place change with weights on inducing sections -/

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

variable (A : TestCompacts ℚ (ambientGroup ℚ)) (hA : IsMaximalCompact A.K)
  (dg : Measure (normOneSubgroup ℚ (ambientGroup ℚ))) [dg.IsHaarMeasure] (f : A.normOne)
  (D : DiscreteComponent.{w} ℚ (group ℚ)) {L : Submodule ℝ ℝ}
  (ν : Measure ↥(axis ⊓ Lᗮ))

local notation "P₀" => (Σ t : ℝ, D.support t)

/-- Weights acting on the actual section spaces over the spectral quotient. -/
abbrev SectionWeights (L : Submodule ℝ ℝ) :=
  ∀ (p : P₀) (x : ↥(axis ⊓ Lᗮ)),
    (discreteSections ℚ A hA p.2.val (occurs_main D p.2.property) x.val).E →L[ℂ]
    (discreteSections ℚ A hA p.2.val (occurs_main D p.2.property) x.val).E

variable (W : SectionWeights A hA D L) (r : ∀ t : ℝ, D.support t → ↥(axis ⊓ Lᗮ) → ℂ)

/-- Discrete coefficient times outside coefficient times weighted induced trace. -/
def weightedSectionTerm (p : P₀) (x : ↥(axis ⊓ Lᗮ)) : ℂ :=
  D.data.aDisc p.2.val * (r p.1 p.2 x * weightedTrace ℚ A hA p.2.val
    (occurs_main D p.2.property) dg f (axis ⊓ Lᗮ) (W p) x)

local notation "z₀" => weightedSectionTerm A hA dg f D W
local notation "s₀" => Set.Finite.toFinset (finite_sectionVisible A hA D dg f)

/-- The integral summed over all radius and class pairs. -/
def weightedSectionPairing : ℂ := ∑' p, ∫ x, z₀ r p x ∂ν

private theorem weightedSectionTerm_zero {p : P₀} (hp : p ∉ s₀) : z₀ r p = 0 := by
  have hh : p ∉ sectionVisible A hA D dg f := by simpa using hp
  funext x
  have hz : (discreteSections ℚ A hA p.2.val (occurs_main D p.2.property) x.val).action dg f.val = 0 :=
    Classical.byContradiction fun hn => hh ⟨x.val, hn⟩
  simp only [weightedSectionTerm, weightedTrace, hz, ContinuousLinearMap.comp_zero,
    operatorTrace_zero, mul_zero, Pi.zero_apply]

theorem weightedSectionPairing_finite :
    weightedSectionPairing A hA dg f D ν W r = ∑ p ∈ s₀, ∫ x, z₀ r p x ∂ν :=
  tsum_eq_sum fun p hp => by simp [weightedSectionTerm_zero A hA dg f D W r hp]

theorem weightedSectionPairing_hasSum :
    HasSum (fun t => ∑' π : D.support t, ∫ x, z₀ r ⟨t, π⟩ x ∂ν)
      (weightedSectionPairing A hA dg f D ν W r) := by
  have hs : Summable (fun p => ∫ x, z₀ r p x ∂ν) :=
    summable_of_ne_finset_zero (s := s₀)
      fun p hp => by simp [weightedSectionTerm_zero A hA dg f D W r hp]
  exact hs.hasSum.sigma (fun t => (hs.sigma_factor t).hasSum)

variable [ν.IsAddHaarMeasure] {V T : Finset (FinitePlace ℚ)} {M B : Submodule ℝ ℝ}
  (hw : ∀ p ∈ sectionVisible A hA D dg f, ControlledWeight ℚ A hA p.2.val
    (occurs_main D p.2.property) dg f (axis ⊓ Lᗮ) (W p))

include hw

theorem weightedSection_absolute (hr : ∀ p : P₀, AnalyticEstimate (r p.1 p.2)) :
    (∀ p, Integrable (z₀ r p) ν) ∧ Summable (fun p => ∫ x, ‖z₀ r p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₀ r p x) ν ∧
      (∫ x, ∑' p, z₀ r p x ∂ν) = weightedSectionPairing A hA dg f D ν W r := by
  have hi : ∀ p, Integrable (z₀ r p) ν := by
    intro p
    by_cases hp : p ∈ s₀
    · exact (integrable_weightedTrace ℚ A hA p.2.val (occurs_main D p.2.property) dg f _
        (W p) (hw p (by simpa using hp)) (hr p) ν).const_mul _
    · rw [weightedSectionTerm_zero A hA dg f D W r hp]
      exact integrable_zero _ _ _
  have he (x : ↥(axis ⊓ Lᗮ)) : (∑' p, z₀ r p x) = ∑ p ∈ s₀, z₀ r p x :=
    tsum_eq_sum fun p hp => congrFun (weightedSectionTerm_zero A hA dg f D W r hp) x
  refine ⟨hi, summable_of_ne_finset_zero (s := s₀) (fun p hp => ?_), ?_, ?_⟩
  · simp [weightedSectionTerm_zero A hA dg f D W r hp]
  · simp_rw [he]
    exact integrable_finsetSum s₀ fun p _ => hi p
  · simp_rw [he]
    rw [integral_finsetSum s₀ (fun p _ => hi p), weightedSectionPairing_finite]

theorem weightedRadius_absolute (V : Finset (FinitePlace ℚ)) (hL : L ∈ leviSpaces roots axis) :
    let b := fun t => radiusWeight D t V L
    (∀ p, Integrable (z₀ b p) ν) ∧ Summable (fun p => ∫ x, ‖z₀ b p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₀ b p x) ν ∧
      (∫ x, ∑' p, z₀ b p x ∂ν) = weightedSectionPairing A hA dg f D ν W b :=
  weightedSection_absolute A hA dg f D ν W _ hw fun p =>
    outsideAt_estimate (V := V) (orbitCharacter D p.2)
      (discreteCharacter_unitary p.2.val (occurs_main D p.2.property)) hL

theorem weightedChange_absolute (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    (hm : M ∈ leviSpaces (subsystem roots L) axis) (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    let b := fun t => changeWeight D t V T L M B
    (∀ p, Integrable (z₀ b p) ν) ∧ Summable (fun p => ∫ x, ‖z₀ b p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₀ b p x) ν ∧
      (∫ x, ∑' p, z₀ b p x ∂ν) = weightedSectionPairing A hA dg f D ν W b :=
  weightedSection_absolute A hA dg f D ν W _ hw fun p =>
    changeTerm_estimate (orbitCharacter D p.2)
      (discreteCharacter_unitary p.2.val (occurs_main D p.2.property)) i hL hm hb

theorem weightedSectionPairing_split (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis) :
    weightedSectionPairing A hA dg f D ν W (fun t => radiusWeight D t V L) =
      ∑ M ∈ leviSpaces (subsystem roots L) axis, ∑ B ∈ leviSpaces (subsystem roots L) axis,
        weightedSectionPairing A hA dg f D ν W (fun t => changeWeight D t V T L M B) := by
  let S := leviSpaces (subsystem roots L) axis
  let g := fun (p : P₀) M B => z₀ (fun t => changeWeight D t V T L M B) p
  have he (p : P₀) : (∫ x, z₀ (fun t => radiusWeight D t V L) p x ∂ν) =
      ∑ M ∈ S, ∑ B ∈ S, ∫ x, g p M B x ∂ν := by
    have hg : ∀ M ∈ S, ∀ B ∈ S, Integrable (g p M B) ν := fun _ hm _ hb =>
      (weightedChange_absolute A hA dg f D ν W hw i hL hm hb).1 p
    calc
      _ = ∫ x, ∑ M ∈ S, ∑ B ∈ S, g p M B x ∂ν := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [weightedSectionTerm, radiusWeight]
        rw [outsideAt_split (orbitCharacter D p.2)
          (discreteCharacter_unitary p.2.val (occurs_main D p.2.property)) hL i]
        simp only [OutsideSplitting.convolution, Finset.sum_mul, Finset.mul_sum, g, S, weightedSectionTerm,
          changeWeight, changeTerm]
      _ = _ := by
        rw [integral_finsetSum S (fun M hm => integrable_finsetSum S (hg M hm))]
        exact Finset.sum_congr rfl fun M hm => integral_finsetSum S (hg M hm)
  simp_rw [weightedSectionPairing_finite, he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
