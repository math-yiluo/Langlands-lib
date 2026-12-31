import Langlands.TraceFormula.Ordinary.OutsideSplitEntryDecay
import Langlands.TraceFormula.Ordinary.SectionBlocks

/-! # Integrability of weighted traces for a split inducing class -/

noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa Langlands.GMFamily
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

/-- Polynomial growth of a scalar weight costs only finitely many decay orders. -/
theorem integrable_rapid_controlled {L : Submodule ℝ ℝ} {r h : ↥L → ℂ} {g : ℝ → ℂ}
    (hr : OutsideEstimate.AnalyticEstimate r) (hg : g ∈ rapidScalars)
    (hh : ControlledScalar (fun x : L => x.val) h) (ν : Measure L) [ν.IsAddHaarMeasure] :
    Integrable (fun x : L => r x * (g x.val * h x)) ν := by
  obtain ⟨mg, bg⟩ := mem_rapidScalars.mp hg
  obtain ⟨mh, d, c, bc⟩ := hh
  apply hr.integrable_mul ν ((mg.comp measurable_subtype_coe).mul mh).aestronglyMeasurable
  intro n
  obtain ⟨b, hb⟩ := bg (d + n)
  refine ⟨|c| * b, fun x => ?_⟩
  change ‖g x.val * h x‖ * (1 + ‖x.val‖) ^ n ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖g x.val‖ * (|c| * (1 + ‖x.val‖) ^ d) * (1 + ‖x.val‖) ^ n := by
      gcongr
      exact (bc x).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity))
    _ = |c| * (‖g x.val‖ * (1 + ‖x.val‖) ^ (d + n)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb x.val) (abs_nonneg _)

namespace SplitDual.Upper

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : C.normOne) (L : Submodule ℝ ℝ)

local notation "R₀" => discreteSections F C hC π hπ
local notation "b₀" => sectionBasis F C hC π hπ dg f
local notation "bₓ" => twistedBasis F C hC π hπ dg f

variable (W : ∀ x : L, (discreteSections F C hC π hπ x.val).E →L[ℂ]
  (discreteSections F C hC π hπ x.val).E)

/-- Trace of the integrated induced test with the weight acting on the left. -/
def weightedTrace (x : L) : ℂ :=
  operatorTrace (W x ∘L (R₀ x.val).action dg f.val)

/-- Only the entries on the test block need growth and measurability estimates. -/
def ControlledWeight : Prop :=
  ∀ i ∈ (b₀).block, ∀ j ∈ (b₀).block, ControlledScalar (fun x : L => x.val)
    (fun x => ⟪bₓ x.val i, W x (bₓ x.val j)⟫_ℂ)

theorem integrable_weightedTrace (hw : ControlledWeight F C hC π hπ dg f L W)
    {r : L → ℂ} (hr : OutsideEstimate.AnalyticEstimate r)
    (ν : Measure L) [ν.IsAddHaarMeasure] :
    Integrable (fun x => r x * weightedTrace F C hC π hπ dg f L W x) ν := by
  simp_rw [weightedTrace, discreteSections_weightedTrace F C hC π hπ dg f, Finset.mul_sum]
  exact integrable_finsetSum (b₀).block fun i hi => integrable_finsetSum (b₀).block fun j hj =>
    integrable_rapid_controlled hr (twistedBasis_entry_rapid F C hC π hπ dg f j i) (hw i hi j hj) ν

universe w

variable (D : DiscreteComponent.{w} F (group F)) {t : ℝ} {V : Finset (FinitePlace F)}

theorem integrable_weightedTrace_of_support (hp : π ∈ D.support t)
    {q : (spectrum F).Family V} (hq : SelectedParameter D π q) (hL : L ∈ leviSpaces roots axis)
    (T : ∀ x : ↥(axis ⊓ Lᗮ), (R₀ x.val).E →L[ℂ] (R₀ x.val).E)
    (ht : ControlledWeight F C hC π hπ dg f (axis ⊓ Lᗮ) T)
    (ν : Measure ↥(axis ⊓ Lᗮ)) [ν.IsAddHaarMeasure] :
    Integrable (fun x : ↥(axis ⊓ Lᗮ) => axisOutside (axisTranslate q x.val) L *
      weightedTrace F C hC π hπ dg f (axis ⊓ Lᗮ) T x) ν :=
  integrable_weightedTrace F C hC π hπ dg f _ T ht (estimate_of_support D hp hq hL) ν

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
