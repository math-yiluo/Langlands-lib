import Langlands.TraceFormula.Local.ConstantTerm.Basic
import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof

/-! # The change of Haar measures for the normalized constant term -/

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory

universe u v w z

/-- Rescaling the ambient and Levi Haar measures by `a` and `b` multiplies the normalized
constant term by `a / b`. -/
theorem constantTermMes : ConstantTermMesStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C P dg _ dm _ ω f a b ha hb
  funext y
  simp only [LeviChart.constantTerm, Pi.smul_apply]
  rw [P.toIwasawaChart.radicalMeasure_smul dg dm ha hb, integral_smul_nnreal_measure]
  rw [NNReal.smul_def, Complex.real_smul, smul_eq_mul]
  exact mul_left_comm _ _ _

end Langlands.TraceFormula.Local.ConstantTerm
