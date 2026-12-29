import Langlands.TraceFormula.Local.ConstantTerm.Basic

/-! # Compact conjugation of the normalized constant term -/

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory

universe u v w z

/-- The character-weighted conjugation action of `K` fixes the normalized constant term. -/
theorem constantTermConjugation : ConstantTermConjugationStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ M _ _ _ _ _ _ _ _ Y _ B C P dg _ dm _ ω f k₀ hk₀
  let t : P.K := ⟨k₀, hk₀⟩
  let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl P.U) (MeasurableEquiv.mulRight t)
  have he : MeasurePreserving e (P.radicalMeasure dg dm) (P.radicalMeasure dg dm) := by
    unfold IwasawaChart.radicalMeasure
    split
    · rename_i h
      obtain ⟨du, _, dk, _, hν⟩ := h.choose_spec.1
      rw [hν]
      letI := CompactFactorization.isMulRightInvariant_of_compactSpace dk
      exact (MeasurePreserving.id du).prod (measurePreserving_mul_right dk t)
    · exact ⟨e.measurable, Measure.map_zero e⟩
  funext y
  unfold LeviChart.constantTerm
  congr 1
  have hU (q : P.U × P.K) : (e q).1 = q.1 := rfl
  have hK (q : P.U × P.K) : (e q).2.val = q.2.val * k₀ := rfl
  simpa only [hU, hK, map_mul, Units.val_mul, B.conj_mul, mul_assoc] using
    he.integral_comp' (fun q => (ω q.2.val : ℂ) * f (B.conj q.2.val (B.right (P.j y) q.1.val)))

end Langlands.TraceFormula.Local.ConstantTerm
