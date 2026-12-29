import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof
import Langlands.TraceFormula.Local.ConstantTerm.Parabolic

/-! # Agreement of the two normalized constant terms on Schwartz–Bruhat functions -/

namespace Langlands.TraceFormula.Local.ConstantTerm

universe u v w z

/-- A product of Haar measures satisfying the Iwasawa formula gives the same
normalized constant term in the Levi chart and its induced parabolic chart. -/
theorem constantTermParabolic : ConstantTermParabolicStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C P h dg _ dm _ du hdu dk hdk hi
  constructor
  · unfold IwasawaChart.IsIwasawaMeasure IwasawaChart.iwasawaMap at hi
    simp only [mul_assoc] at hi
    exact hi
  have hν := (iwasawaMeasure P.toIwasawaChart dg dm).2.1 (du.prod dk)
    ⟨du, hdu, dk, hdk, rfl⟩ hi
  intro ω f y
  unfold LeviChart.constantTerm
  rw [← hν]
  rfl

end Langlands.TraceFormula.Local.ConstantTerm
