import Langlands.TraceFormula.Ordinary.IsotypicExpansion
import Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

/-! # Weighted traces and their character coefficients -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

universe u v w

/-- A finite family of terms, with their scalar weights before collection by class. -/
structure TraceFamily (H : Type u) [Group H] [TopologicalSpace H] where
  ι : Type w
  [finiteIndex : Fintype ι]
  term : ι → TraceTerm.{u,v} H
  weight : ι → ℂ

attribute [instance] TraceFamily.finiteIndex

variable {H : Type u} [Group H] [TopologicalSpace H]

namespace TraceFamily

variable (D : TraceFamily.{u,v,w} H)

/-- Collect the multiplicity traces from all terms before selecting a spectrum. -/
def coefficient (π : UnitaryClass.{u,v} H) : ℂ :=
  ∑ i, D.weight i * (D.term i).coefficient π

theorem exists_term {π : UnitaryClass.{u,v} H} (h : D.coefficient π ≠ 0) :
    ∃ i, D.weight i ≠ 0 ∧ (D.term i).coefficient π ≠ 0 := by
  by_contra! hz
  apply h
  apply Finset.sum_eq_zero
  intro i _
  by_cases hw : D.weight i = 0
  · rw [hw, zero_mul]
  · rw [hz i hw, mul_zero]

theorem occurs {π : UnitaryClass.{u,v} H} (h : D.coefficient π ≠ 0) :
    ∃ i, D.weight i ≠ 0 ∧ π ∈ Set.range (D.term i).classOf := by
  obtain ⟨i, hi, he⟩ := D.exists_term h
  exact ⟨i, hi, by_contra fun hn => he ((D.term i).coefficient_zero hn)⟩

variable (s : Set (UnitaryClass.{u,v} H))

/-- Selected classes which survive collection, allowing cancellation among terms. -/
def support : Set (UnitaryClass.{u,v} H) := {π | π ∈ s ∧ D.coefficient π ≠ 0}

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (f : C_c(H, ℂ))

/-- Sum of traces before decomposition into characters. -/
def trace : ℂ := ∑ i, D.weight i * (D.term i).trace s μ f

/-- Scalar approximation and dimension estimates for each selected action. -/
def Estimated : Prop := ∀ i, HasTranslateEstimate (D.term i).ρ μ
  (selectedSpan ((D.term i).parts s)) f

variable [IsTopologicalGroup H] [Measure.IsMulLeftInvariant μ]

theorem traceClass (he : D.Estimated s μ f) (i : D.ι) :
    IsTraceClass ((D.term i).compression s μ f) :=
  SelectedTrace.traceClass (D.term i).ρ (D.term i).isometry μ
    (fun x => ((D.term i).continuous x).aestronglyMeasurable) _
    (invariant ((D.term i).parts s)) (D.term i).U f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) (he i)

theorem traceable (he : D.Estimated s μ f) (π : D.support s) :
    π.val.Traceable μ f := by
  obtain ⟨i, _, hi⟩ := D.exists_term π.property.2
  exact ((D.term i).expansion s μ f (D.traceClass s μ f he i)).1 ⟨π, π.property.1⟩ hi

/-- Absolute expansion with coefficients collected across the family. -/
theorem expansion (he : D.Estimated s μ f) :
    HasSum (fun π : s => D.coefficient π * π.val.character μ f) (D.trace s μ f) := by
  have hsum (i : D.ι) := (((D.term i).expansion s μ f
    (D.traceClass s μ f he i)).2).mul_left (D.weight i)
  simp only [coefficient, Finset.sum_mul, mul_assoc, trace]
  exact hasSum_sum (f := fun i (π : s) =>
    D.weight i * ((D.term i).coefficient π * π.val.character μ f)) fun i _ => hsum i

theorem expansion_support (he : D.Estimated s μ f) :
    HasSum (fun π : D.support s => D.coefficient π * π.val.character μ f)
      (D.trace s μ f) := by
  let e : D.support s → s := fun π => ⟨π, π.property.1⟩
  have hi : Function.Injective e :=
    fun _ _ h => Subtype.ext (congrArg (fun π : s => π.val) h)
  refine (hi.hasSum_iff (f := fun π : s => D.coefficient π * π.val.character μ f)
    (fun π hπ => ?_)).mpr (D.expansion s μ f he)
  rw [show D.coefficient π = 0 from by_contra fun hn =>
    hπ ⟨⟨π, π.property, hn⟩, rfl⟩, zero_mul]

variable {Z : Subgroup H}

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [IsTopologicalGroup H] in
private theorem translateSpace_eq (i : D.ι) (A : Submodule ℂ (D.term i).E)
    (a : H → ℂ) (hZ : Z ≤ Subgroup.center H) (z : Z) :
    translateSpace (D.term i).ρ A (fun x => a (z.val * x)) =
      translateSpace (D.term i).ρ A a := by
  have h (g x : H) : z.val * (g⁻¹ * x) = g⁻¹ * (z.val * x) := by
    rw [← mul_assoc, ← Subgroup.mem_center_iff.mp (hZ z.property) g⁻¹, mul_assoc]
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    refine ⟨hx, fun n c k hk => hr n c k fun y => ?_⟩
    simp only [h]
    exact hk (z.val * y)
  · rintro ⟨hx, hr⟩
    refine ⟨hx, fun n c k hk => hr n c k fun y => ?_⟩
    simpa only [h, inv_mul_cancel_left] using hk (z.val⁻¹ * y)

omit [SecondCountableTopology H] [IsFiniteMeasureOnCompacts μ] in
/-- The same scalar approximation rates work on all central translates. -/
theorem estimated_translate (he : D.Estimated s μ f) (hZ : Z ≤ Subgroup.center H) (z : Z) :
    D.Estimated s μ (CentralLift.translate z f) := by
  intro i
  obtain ⟨a, d, B, C, hB, hC, ha, hd, hb, hc⟩ := he i
  refine ⟨fun n x => a n (z.val * x), d, B, C, hB, hC,
    fun n => (ha n).comp_mul_left z.val, ?_, ?_, ?_⟩
  · intro n
    rw [D.translateSpace_eq i _ (a n) hZ z]
    exact hd n
  · intro n
    rw [D.translateSpace_eq i _ (a n) hZ z]
    exact hb n
  · intro n
    exact (integral_mul_left_eq_self (μ := μ) (fun y => ‖f y - a n y‖) z.val).le.trans (hc n)

end TraceFamily

end Langlands.TraceFormula.Ordinary
