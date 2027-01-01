import Langlands.TraceFormula.Ordinary.OutsideSplitMixed
import Langlands.TraceFormula.Ordinary.OutsideSplitAt
import Langlands.TraceFormula.Ordinary.OutsideSplitForward

/-! # Integrated chamber splitting at one radius for split SL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Langlands.Global Langlands.CompactIwasawa Langlands.GMFamily
open scoped CategoryTheory.MonObj Classical
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
open ChamberSplitting OutsideSplitting
universe w

variable (F : Type) [Field F] [NumberField F]
  (A : TestCompacts F (ambientGroup F)) (hA : IsMaximalCompact A.K)
  (D : DiscreteComponent.{w} F (group F)) (t : ℝ)
  (hC : HasCocharacterBasis D.data.frame) (hK : IsMaximalCompact D.A.D.K)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : A.normOne)

local notation "P₀" => (D.support t)
local notation "X₀" => (axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)
local notation "vis" => sectionVisibleAt F A hA D t dg f
local notation "s₀" => Set.Finite.toFinset (finite_sectionVisibleAt F A hA D t hC hK dg f)

include hC hK in
/-- A single enlargement suffices for all the characters detected by the test. -/
theorem exists_visible_level (V : Finset (FinitePlace F)) :
    ∃ T : Finset (FinitePlace F), V ⊆ T ∧ ∀ p ∈ vis, ramified (orbitCharacter D p) ⊆ T := by
  refine ⟨V ∪ (s₀).biUnion (fun p => ramified (orbitCharacter D p)), Finset.subset_union_left, ?_⟩
  intro p hp v hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, by simpa using hp, hv⟩)

/-- Chamber operators over the full axis for each supported class at radius `t`. -/
abbrev RadiusOperators := ∀ (p : P₀) (x : ↥X₀),
  Operators axis (discreteSections F A hA p.val (occurs_main D p.property) x.val).E

variable (ν : Measure ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) (V : Finset (FinitePlace F)) (T : RadiusOperators F A hA D t)

/-- Forward comparisons are needed only on visible blocks and on a conull set,
which may vary with the class and the Levi. -/
def HasSectionRaysAt : Prop := ∀ p ∈ vis, ∀ U ∈ leviSpaces roots axis,
  ∃ B : SectionRays F A hA p.val (occurs_main D p.property) dg f X₀ U (T p),
    ∀ᵐ x : ↥X₀ ∂ν, x ∈ B.keep

/-- The discrete coefficient times the trace of the mixed chamber limit. -/
def mixedAtTerm (p : P₀) (x : ↥X₀) : ℂ := D.data.aDisc p.val *
  mixedTrace F A hA p.val (occurs_main D p.property) dg f x.val V (T p x)

/-- Chamber weights on the full axis with no exceptional twists removed. -/
def chamberAtWeight (U : Submodule ℝ ℝ) : RadiusSectionWeights F A hA D t ⊥ :=
  fun p x => chamberWeight F A hA p.val (occurs_main D p.property) dg f U x.val (T p x)

local notation "z₀" => mixedAtTerm F A hA D t dg f V T
local notation "W₀" => chamberAtWeight F A hA D t dg f T

/-- The term for a single Levi after the chamber sum has split. -/
def mixedAtPiece (U : Submodule ℝ ℝ) := weightedAtTerm F A hA D t dg f (W₀ U)
  (fun p => axisCoefficient (orbitCharacter D p) V U)

local notation "z₁" => mixedAtPiece F A hA D t dg f V T

private theorem mixedAtTerm_zero {p : P₀} (hp : p ∉ vis) : z₀ p = 0 := by
  funext x
  have hz : (discreteSections F A hA p.val (occurs_main D p.property) x.val).action dg f.val = 0 :=
    Classical.byContradiction fun hn => hp ⟨x.val, hn⟩
  simp only [mixedAtTerm, mixedTrace, hz, ContinuousLinearMap.comp_zero, operatorTrace_zero,
    Pi.zero_apply]
  rw [tendsto_const_nhds.limUnder_eq, mul_zero]

private theorem mixedAtPiece_zero (U : Submodule ℝ ℝ) {p : P₀} (hp : p ∉ vis) : z₁ U p = 0 := by
  funext x
  have hz : (discreteSections F A hA p.val (occurs_main D p.property) x.val).action dg f.val = 0 :=
    Classical.byContradiction fun hn => hp ⟨x.val, hn⟩
  simp only [mixedAtPiece, weightedAtTerm, weightedTrace, hz, ContinuousLinearMap.comp_zero,
    operatorTrace_zero, mul_zero, Pi.zero_apply]

/-- The sum of the integrated mixed terms at a fixed radius. -/
def mixedAtPairing : ℂ := ∑' p, ∫ x, z₀ p x ∂ν

private theorem finite_exchange {Idx X : Type*} [MeasurableSpace X] {m : Measure X}
    (g : Idx → X → ℂ) {s : Set Idx} (hs : s.Finite)
    (hz : ∀ p ∉ s, g p = 0) (hi : ∀ p, Integrable (g p) m) :
    (∀ p, Integrable (g p) m) ∧ Summable (fun p => ∫ x, ‖g p x‖ ∂m) ∧
      Integrable (fun x => ∑' p, g p x) m ∧
      (∫ x, ∑' p, g p x ∂m) = ∑' p, ∫ x, g p x ∂m := by
  have hz' (p) (hp : p ∉ hs.toFinset) : g p = 0 := hz p (by simpa using hp)
  have he (x) : (∑' p, g p x) = ∑ p ∈ hs.toFinset, g p x :=
    tsum_eq_sum fun p hp => congrFun (hz' p hp) x
  refine ⟨hi, summable_of_ne_finset_zero (s := hs.toFinset) (fun p hp => ?_), ?_, ?_⟩
  · simp [hz' p hp]
  · simp_rw [he]
    exact integrable_finsetSum _ fun p _ => hi p
  · simp_rw [he]
    rw [integral_finsetSum _ (fun p _ => hi p)]
    symm
    exact tsum_eq_sum fun p hp => by simp [hz' p hp]

variable [ν.IsAddHaarMeasure] (hb : HasSectionRaysAt F A hA D t dg f ν T)
  (hv : ∀ p ∈ sectionVisibleAt F A hA D t dg f, ramified (orbitCharacter D p) ⊆ V)

include hb

theorem integrable_mixedAtPiece {U : Submodule ℝ ℝ} (hU : U ∈ leviSpaces roots axis) (p : P₀) :
    Integrable (z₁ U p) ν := by
  by_cases hp : p ∈ vis
  · obtain ⟨B, hB⟩ := hb p hp U hU
    have hi := integrable_weightedTrace F A hA p.val (occurs_main D p.property) dg f X₀ _
      (rayWeight_controlled F A hA p.val (occurs_main D p.property) dg f X₀ U (T p) B hU)
      (outsideAt_axis_estimate (V := V) (orbitCharacter D p)
        (discreteCharacter_unitary p.val (occurs_main D p.property)) hU) ν
    apply (hi.const_mul (D.data.aDisc p.val)).congr
    filter_upwards [hB] with x hx
    simp only [mixedAtPiece, weightedAtTerm, weightedTrace, rayWeight, B.cut_eq hx, chamberAtWeight]
  rw [mixedAtPiece_zero F A hA D t dg f V T U hp]
  exact integrable_zero _ _ _

include hv in
theorem ae_mixedAtTerm_eq (p : P₀) :
    ∀ᵐ x : ↥X₀ ∂ν, z₀ p x = ∑ U ∈ leviSpaces roots axis, z₁ U p x := by
  by_cases hp : p ∈ vis
  · obtain ⟨B, hB⟩ := hb p hp ⊥ ambient
    have ht : ∀ᵐ x : ↥X₀ ∂ν, TestFamilies F A hA p.val (occurs_main D p.property) dg f x.val
        (T p x) := hB.mono fun x hx => B.family x hx
    filter_upwards [ae_mixedTrace_eq F A hA p.val (occurs_main D p.property) dg f V (hv p hp)
      ν (T p) ht] with x hx
    unfold mixedAtTerm
    rw [hx, Finset.mul_sum]
    rfl
  exact Eventually.of_forall fun x => by
    simp [mixedAtTerm_zero F A hA D t dg f V T hp,
      fun U => mixedAtPiece_zero F A hA D t dg f V T U hp]

include hC hK

theorem mixedAtPiece_absolute {U : Submodule ℝ ℝ} (hU : U ∈ leviSpaces roots axis) :
    (∀ p, Integrable (z₁ U p) ν) ∧ Summable (fun p => ∫ x, ‖z₁ U p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₁ U p x) ν ∧
      (∫ x, ∑' p, z₁ U p x ∂ν) = weightedAtPairing F A hA D t dg f ν (W₀ U)
        (fun p => axisCoefficient (orbitCharacter D p) V U) :=
  finite_exchange (m := ν) (z₁ U) (finite_sectionVisibleAt F A hA D t hC hK dg f)
    (fun _ hp => mixedAtPiece_zero F A hA D t dg f V T U hp)
    (integrable_mixedAtPiece F A hA D t dg f ν V T hb hU)

include hv

theorem mixedAt_absolute :
    (∀ p, Integrable (z₀ p) ν) ∧ Summable (fun p => ∫ x, ‖z₀ p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z₀ p x) ν ∧
      (∫ x, ∑' p, z₀ p x ∂ν) = mixedAtPairing F A hA D t dg f ν V T := by
  refine finite_exchange (m := ν) z₀ (finite_sectionVisibleAt F A hA D t hC hK dg f)
    (fun _ hp => mixedAtTerm_zero F A hA D t dg f V T hp) ?_
  intro p
  have hi := integrable_finsetSum (leviSpaces roots axis) fun U hU =>
    integrable_mixedAtPiece F A hA D t dg f ν V T hb hU p
  exact hi.congr (EventuallyEq.symm (ae_mixedAtTerm_eq F A hA D t dg f ν V T hb hv p))

theorem mixedAtPairing_split :
    mixedAtPairing F A hA D t dg f ν V T =
      ∑ U ∈ leviSpaces roots axis, weightedAtPairing F A hA D t dg f ν (W₀ U)
        (fun p => axisCoefficient (orbitCharacter D p) V U) := by
  have he : mixedAtPairing F A hA D t dg f ν V T = ∑ p ∈ s₀, ∫ x, z₀ p x ∂ν := by
    apply tsum_eq_sum
    intro p hp
    simp [mixedAtTerm_zero F A hA D t dg f V T (p := p) (by simpa using hp)]
  rw [he]
  simp_rw [weightedAtPairing_finite F A hA D t hC hK]
  rw [Finset.sum_comm (s := leviSpaces roots axis)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_congr_ae (ae_mixedAtTerm_eq F A hA D t dg f ν V T hb hv p)]
  exact integral_finsetSum _ fun U hU =>
    integrable_mixedAtPiece F A hA D t dg f ν V T hb hU p

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
