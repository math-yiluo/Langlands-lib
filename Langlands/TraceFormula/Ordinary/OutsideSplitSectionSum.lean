import Langlands.TraceFormula.Ordinary.OutsideSplitSections
import Langlands.TraceFormula.Ordinary.OutsideSplitPrincipalSum

/-! # Norm-one section traces in the rational outside sum -/

noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open MeasureTheory Langlands.GMFamily Langlands.Global Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
open InducingKernel OutsideSplitting

theorem principalOp_smul (F : Type) [Field F] [NumberField F]
    (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
    (χ : HeckeCharacter F) (x : ℝ) (hu : χ.IsUnitary) (c : ℂ) (a : C.ordinary.space) :
    principalOp F C hC χ x hu (c • a) = c • principalOp F C hC χ x hu a := by
  apply ContinuousLinearMap.ext
  intro v
  rw [_root_.smul_apply, principalOp_apply, principalOp_apply, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact mul_smul c (adelicTest C a g) _

universe w

variable (A : TestCompacts ℚ (ambientGroup ℚ)) (hA : IsMaximalCompact A.K)
  (dg : Measure (normOneSubgroup ℚ (ambientGroup ℚ))) [dg.IsHaarMeasure]
  (f : A.normOne) (D : DiscreteComponent.{w} ℚ (group ℚ))
  {L : Submodule ℝ ℝ} (ν : Measure ↥(axis ⊓ Lᗮ))
  (r : ∀ t : ℝ, D.support t → ↥(axis ⊓ Lᗮ) → ℂ)

local notation "P" => (Σ t : ℝ, D.support t)

/-- The discrete coefficient times a scalar weight and the trace of the
norm-one section action, indexed by the radius and discrete class. -/
def sectionTerm (p : P) (x : ↥(axis ⊓ Lᗮ)) : ℂ :=
  D.data.aDisc p.2.val * (r p.1 p.2 x * operatorTrace
    ((discreteSections ℚ A hA p.2.val (occurs_main D p.2.property) x.val).action dg f.val))

theorem sectionTerm_eq (a : A.ordinary.space) :
    sectionTerm A hA dg (A.toNormOne a) D r =
      principalTerm A hA ((ambientScale ℚ A hA dg : ℂ) • a) D r := by
  funext p x
  unfold sectionTerm principalTerm
  rw [principalOp_smul]
  exact congrArg (fun T => D.data.aDisc p.2.val * (r p.1 p.2 x * operatorTrace T))
    (discreteSections_action ℚ A hA p.2.val (occurs_main D p.2.property) x.val dg a)

theorem sectionTerm_hasSum :
    HasSum (fun t => ∑' π : D.support t, ∫ x, sectionTerm A hA dg f D r ⟨t, π⟩ x ∂ν)
      (∑' p, ∫ x, sectionTerm A hA dg f D r p x ∂ν) := by
  obtain ⟨a, rfl⟩ := A.toNormOne_surjective f
  rw [sectionTerm_eq]
  exact principalTerm_hasSum A hA _ D ν r

variable [ν.IsAddHaarMeasure] {V T : Finset (FinitePlace ℚ)}

theorem sectionTerm_absolute (V : Finset (FinitePlace ℚ)) (hL : L ∈ leviSpaces roots axis) :
    let z := sectionTerm A hA dg f D (fun t => radiusWeight D t V L)
    (∀ p, Integrable (z p) ν) ∧ Summable (fun p => ∫ x, ‖z p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z p x) ν ∧
      (∫ x, ∑' p, z p x ∂ν) = ∑' p, ∫ x, z p x ∂ν := by
  obtain ⟨a, rfl⟩ := A.toNormOne_surjective f
  rw [sectionTerm_eq]
  exact principalTerm_absolute A hA _ D ν V hL

theorem sectionChange_absolute (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    {M B : Submodule ℝ ℝ} (hm : M ∈ leviSpaces (subsystem roots L) axis)
    (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    let z := sectionTerm A hA dg f D (fun t => changeWeight D t V T L M B)
    (∀ p, Integrable (z p) ν) ∧ Summable (fun p => ∫ x, ‖z p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z p x) ν ∧
      (∫ x, ∑' p, z p x ∂ν) = ∑' p, ∫ x, z p x ∂ν := by
  obtain ⟨a, rfl⟩ := A.toNormOne_surjective f
  rw [sectionTerm_eq]
  exact principalChange_absolute A hA _ D ν i hL hm hb

theorem sectionTerm_split (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis) :
    (∑' p, ∫ x, sectionTerm A hA dg f D (fun t => radiusWeight D t V L) p x ∂ν) =
      ∑ M ∈ leviSpaces (subsystem roots L) axis, ∑ B ∈ leviSpaces (subsystem roots L) axis,
        ∑' p, ∫ x, sectionTerm A hA dg f D (fun t => changeWeight D t V T L M B) p x ∂ν := by
  obtain ⟨a, rfl⟩ := A.toNormOne_surjective f
  simp only [sectionTerm_eq]
  exact principalTerm_split A hA _ D ν i hL

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
