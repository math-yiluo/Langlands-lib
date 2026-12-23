import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.TraceFormula.Ordinary.NormalizedHaar

/-! # Change of norm-one Haar measure in the discrete trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open CategoryTheory AlgebraicGeometry
open scoped CompactlySupported NNReal

namespace Langlands.TraceFormula.Ordinary

universe u v w

section

variable {H : Type u} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (D : TraceFamily.{u,v,w} H) (s : Set (UnitaryClass.{u,v} H))
    (dg dg' : Measure H) (f : C_c(H, ℂ)) (c : ℝ≥0)

theorem TraceFamily.estimated_smul_measure (he : D.Estimated s dg f) :
    D.Estimated s (c • dg) f := by
  intro i
  obtain ⟨a, d, B, C, hB, hC, ha, hd, hb, hc⟩ := he i
  refine ⟨a, d, B, c * C, hB, mul_nonneg c.coe_nonneg hC,
    fun n => (ha n).smul_measure_nnreal, hd, hb, fun n => ?_⟩
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hc n) c.coe_nonneg

variable [BorelSpace H] [SecondCountableTopology H] [IsFiniteMeasureOnCompacts dg]
    [IsFiniteMeasureOnCompacts dg']

theorem UnitaryClass.character_change_measure (π : UnitaryClass.{u,v} H)
    (h : dg' = c • dg) (ht : π.Traceable dg f) :
    π.character dg' f = ((c : ℝ) : ℂ) * π.character dg f := by
  have hop : π.model.integrated dg' f = ((c : ℝ) : ℂ) • π.model.integrated dg f := by
    ext x : 1
    rw [smul_apply, UnitaryModel.integrated_apply,
      UnitaryModel.integrated_apply, h, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.coe_smul]
  rw [character, hop, operatorTrace_smul _ _ ht]
  rfl

variable [IsTopologicalGroup H] [Measure.IsMulLeftInvariant dg] [Measure.IsMulLeftInvariant dg']

theorem TraceFamily.trace_change_measure (h : dg' = c • dg) (he : D.Estimated s dg f) :
    D.trace s dg' f = ((c : ℝ) : ℂ) * D.trace s dg f := by
  have he' : D.Estimated s dg' f := h.symm ▸ D.estimated_smul_measure s dg f c he
  apply (D.expansion_support s dg' f he').unique
  refine ((D.expansion_support s dg f he).mul_left ((c : ℝ) : ℂ)).congr_fun fun π => ?_
  rw [UnitaryClass.character_change_measure dg dg' f c π.val h (D.traceable s dg f he π),
    mul_left_comm]

end

open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace DiscreteComponent

attribute [local instance] haar

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (D : DiscreteComponent.{w} F G) {A : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (e : RealCharacterDual F G ≃L[ℝ] A)
    [MeasurableSpace A] [BorelSpace A]

/-- The normalized height fibre measured in units of the component Haar. -/
def fibreFactor : ℝ≥0 := Measure.haarScalarFactor (ordinaryDatum.fibreHaar D.data.induction.hG e) D.dg

theorem fibreFactor_pos : 0 < D.fibreFactor e :=
  Measure.haarScalarFactor_pos_of_isHaarMeasure _ _

theorem fibreHaar_eq : ordinaryDatum.fibreHaar D.data.induction.hG e = D.fibreFactor e • D.dg :=
  Measure.isMulLeftInvariant_eq_smul _ _

variable (s : Set (UnitaryClass.{0,0} (normOneSubgroup F G))) (f : C_c(normOneSubgroup F G, ℂ))

theorem estimated_fibre (he : D.data.family.Estimated s D.dg f) :
    D.data.family.Estimated s (ordinaryDatum.fibreHaar D.data.induction.hG e) f := by
  rw [D.fibreHaar_eq e]
  exact D.data.family.estimated_smul_measure s D.dg f _ he

theorem trace_fibre (he : D.data.family.Estimated s D.dg f) :
    D.data.family.trace s (ordinaryDatum.fibreHaar D.data.induction.hG e) f =
      ((D.fibreFactor e : ℝ) : ℂ) * D.data.family.trace s D.dg f :=
  D.data.family.trace_change_measure s D.dg _ f _ (D.fibreHaar_eq e) he

end DiscreteComponent
end Langlands.TraceFormula.Ordinary
