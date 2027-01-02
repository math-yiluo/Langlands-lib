import Langlands.TraceFormula.Ordinary.OutsideSplitMixedAt
import Langlands.TraceFormula.Ordinary.OutsideSplitOrigin

/-! # The ordinary and weighted traces in the rank-one chamber splitting -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Langlands.Global Langlands.CompactIwasawa Langlands.GMFamily
open scoped CategoryTheory.MonObj Classical InnerProductSpace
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

variable (ν : Measure ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) (V : Finset (FinitePlace F))
  (T : RadiusOperators F A hA D t)

theorem axis_levis : leviSpaces roots axis = {⊥, axis} := by
  ext U
  rcases eq_bot_or_eq_top U with rfl | rfl
  · exact iff_of_true ambient (Finset.mem_insert_self _ _)
  exact iff_of_true (self_mem_leviSpaces root_set axis_levi)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem roots_central : centralSpace roots = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have h : x ∈ (ℝ ∙ (2 : ℝ))ᗮ :=
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx 2) (by simp [roots])
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Real.inner_apply] at h
  simpa using h

/-- One conull comparison on the full ray for each visible class. -/
def HasAxisRaysAt : Prop := ∀ p ∈ vis,
  ∃ B : SectionRays F A hA p.val (occurs_main D p.property) dg f X₀ axis (T p),
    ∀ᵐ x : ↥X₀ ∂ν, x ∈ B.keep

variable (hb : HasAxisRaysAt F A hA D t dg f ν T)
  (hv : ∀ p ∈ sectionVisibleAt F A hA D t dg f, ramified (orbitCharacter D p) ⊆ V)

include hb in
theorem sectionRays_of_axis : HasSectionRaysAt F A hA D t dg f ν T := by
  intro p hp U _
  obtain ⟨B, hB⟩ := hb p hp
  rcases eq_bot_or_eq_top U with rfl | rfl
  · exact ⟨B.atBot, hB⟩
  exact ⟨B, hB⟩

local notation "W₀" => chamberAtWeight F A hA D t dg f T

theorem centralTrace_of_mem (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
    (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
    (L : Submodule ℝ ℝ)
    (S : ∀ x : L, Operators axis (discreteSections F A hA π hπ x.val).E)
    (B : SectionRays F A hA π hπ dg f L axis S) (x : L) (hx : x ∈ B.keep) :
    operatorTrace (chamberWeight F A hA π hπ dg f ⊥ x.val (S x) ∘L
      (discreteSections F A hA π hπ x.val).action dg f.val) =
      operatorTrace ((discreteSections F A hA π hπ x.val).action dg f.val) := by
  unfold chamberWeight
  rw [← roots_central]
  exact B.trace_central (J := fun u : L => (discreteSections F A hA π hπ u.val).E)
    root_set axis_levi x hx _ (discreteSections_traceClass F A hA π hπ x.val dg f)
    (twistedBasis_project F A hA π hπ dg f x.val)

include hb in
theorem ae_centralTrace (p : P₀) (hp : p ∈ vis) :
    ∀ᵐ x : ↥X₀ ∂ν, weightedTrace F A hA p.val (occurs_main D p.property) dg f X₀ (W₀ ⊥ p) x =
      operatorTrace ((discreteSections F A hA p.val (occurs_main D p.property) x.val).action dg f.val) := by
  obtain ⟨B, hB⟩ := hb p hp
  filter_upwards [hB] with x hx
  exact centralTrace_of_mem F A hA dg f p.val (occurs_main D p.property) X₀ (T p) B x hx

include hv in
theorem axisCoefficient_one (p : P₀) (hp : p ∈ vis) :
    axisCoefficient (orbitCharacter D p) V axis = 1 := by
  funext x
  have hu : (orbitCharacter D p).IsUnitary :=
    discreteCharacter_unitary p.val (occurs_main D p.property)
  rw [axisCoefficient, outsideAt_eq_normalizing _ (hv p hp) hu
    (self_mem_leviSpaces root_set axis_levi), OutsideEstimate.values, normalizing_self]
  rfl

variable (r : D.support t → ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ) → ℂ)

/-- The ordinary trace with a scalar density on the full twist line. -/
def traceAtTerm (p : P₀) (x : ↥X₀) : ℂ :=
  D.data.aDisc p.val * (r p x * operatorTrace
    ((discreteSections F A hA p.val (occurs_main D p.property) x.val).action dg f.val))

def traceAtPairing : ℂ := ∑' p, ∫ x, traceAtTerm F A hA D t dg f r p x ∂ν

/-- The identity on each section space, for the ordinary trace. -/
def identityAtWeight : RadiusSectionWeights F A hA D t ⊥ :=
  fun _ _ => ContinuousLinearMap.id ℂ _

local notation "I₀" => identityAtWeight F A hA D t

theorem identityAtWeight_controlled (p : P₀) : ControlledWeight F A hA p.val
    (occurs_main D p.property) dg f X₀ (I₀ p) := by
  intro i _ j _
  simp only [identityAtWeight, ContinuousLinearMap.id_apply,
    orthonormal_iff_ite.mp (twistedBasis F A hA p.val (occurs_main D p.property) dg f _).orthonormal]
  exact ⟨measurable_const, 0, ‖if i = j then (1 : ℂ) else 0‖, fun _ => by simp⟩

theorem traceAtPairing_eq : traceAtPairing F A hA D t dg f ν r =
    weightedAtPairing F A hA D t dg f ν I₀ r := rfl

variable [ν.IsAddHaarMeasure]

include hC hK in
theorem traceAt_absolute (hr : ∀ p, OutsideEstimate.AnalyticEstimate (r p)) :
    let z := traceAtTerm F A hA D t dg f r
    (∀ p, Integrable (z p) ν) ∧ Summable (fun p => ∫ x, ‖z p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z p x) ν ∧
      (∫ x, ∑' p, z p x ∂ν) = traceAtPairing F A hA D t dg f ν r :=
  weightedAt_absolute F A hA D t hC hK dg f ν I₀ r
    (fun p _ => identityAtWeight_controlled F A hA D t dg f p) hr

include hv in
theorem mixedAtPiece_axis :
    mixedAtPiece F A hA D t dg f V T axis =
      weightedAtTerm F A hA D t dg f (W₀ axis) 1 := by
  funext p x
  by_cases hp : p ∈ vis
  · simp only [mixedAtPiece, weightedAtTerm, axisCoefficient_one F A hA D t dg f V hv p hp,
      Pi.one_apply]
  have hz : (discreteSections F A hA p.val (occurs_main D p.property) x.val).action dg f.val = 0 :=
    Classical.byContradiction fun hn => hp ⟨x.val, hn⟩
  simp only [mixedAtPiece, weightedAtTerm, weightedTrace, hz, ContinuousLinearMap.comp_zero,
    operatorTrace_zero, mul_zero]

include hC hK hb in
theorem chamberAt_absolute :
    let z := weightedAtTerm F A hA D t dg f (W₀ axis) 1
    (∀ p, Integrable (z p) ν) ∧ Summable (fun p => ∫ x, ‖z p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z p x) ν ∧
      (∫ x, ∑' p, z p x ∂ν) = weightedAtPairing F A hA D t dg f ν (W₀ axis) 1 := by
  obtain ⟨S, _, hs⟩ := exists_visible_level F A hA D t hC hK dg f ∅
  unfold weightedAtPairing
  rw [← mixedAtPiece_axis F A hA D t dg f S T hs]
  exact mixedAtPiece_absolute F A hA D t hC hK dg f ν S T
    (sectionRays_of_axis F A hA D t dg f ν T hb) (self_mem_leviSpaces root_set axis_levi)

include hC hK hb hv in
theorem mixedAtPairing_two_terms :
    mixedAtPairing F A hA D t dg f ν V T =
      traceAtPairing F A hA D t dg f ν (radiusWeight D t V ⊥) +
        weightedAtPairing F A hA D t dg f ν (W₀ axis) 1 := by
  rw [mixedAtPairing_split F A hA D t hC hK dg f ν V T
    (sectionRays_of_axis F A hA D t dg f ν T hb) hv, axis_levis,
    Finset.sum_pair (show (⊥ : Submodule ℝ ℝ) ≠ axis from bot_ne_top),
    traceAtPairing_eq]
  simp_rw [weightedAtPairing_finite F A hA D t hC hK]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => integral_congr_ae ?_
    filter_upwards [ae_centralTrace F A hA D t dg f ν T hb p (by simpa using hp)] with x hx
    rw [weightedAtTerm, hx]
    rfl
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [weightedAtTerm, axisCoefficient_one F A hA D t dg f V hv p (by simpa using hp),
    Pi.one_apply]

include hC hK in
theorem traceAtPairing_split {V S : Finset (FinitePlace F)} (i : V ⊆ S) :
    traceAtPairing F A hA D t dg f ν (radiusWeight D t V ⊥) =
      ∑ M ∈ leviSpaces (subsystem roots ⊥) axis, ∑ B ∈ leviSpaces (subsystem roots ⊥) axis,
        traceAtPairing F A hA D t dg f ν (changeWeight D t V S ⊥ M B) :=
  weightedAtPairing_split F A hA D t hC hK dg f ν I₀
    (fun p _ => identityAtWeight_controlled F A hA D t dg f p) i ambient

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
