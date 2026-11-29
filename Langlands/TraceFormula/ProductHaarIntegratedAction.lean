import Langlands.Representation.Unitary.IntegratedOperator
import Langlands.Analysis.Local.ProductHaarNormalization
import Mathlib.MeasureTheory.Integral.Prod

/-! # Haar normalization for integrated actions on a direct product -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.TraceFormula

variable {P Q G : Type*} [Group P] [Group Q] [Group G]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace G]
  [IsTopologicalGroup P] [IsTopologicalGroup Q] [IsTopologicalGroup G]
  [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace G]
  [BorelSpace P] [BorelSpace Q] [BorelSpace G]
  [LocallyCompactSpace P] [LocallyCompactSpace Q] [LocallyCompactSpace G]
  [SecondCountableTopology P] [SecondCountableTopology Q] [SecondCountableTopology G]
  (D : P × Q ≃ₜ* G)
  (dp : Measure P) [dp.IsHaarMeasure] (dq : Measure Q) [dq.IsHaarMeasure]
  (dg : Measure G) [dg.IsHaarMeasure]

/-- The factor converting the ambient Haar measure to the pushforward of the two Haar
measures on the direct factors. -/
def productHaarScale : ℝ≥0 :=
  Measure.haarScalarFactor (Measure.map D (dp.prod dq)) dg

omit [LocallyCompactSpace P] [LocallyCompactSpace G]
  [SecondCountableTopology P] [SecondCountableTopology G] in
theorem productHaarScale_pos : 0 < productHaarScale D dp dq dg := by
  let : (Measure.map D (dp.prod dq)).IsHaarMeasure := D.isHaarMeasure_map _
  exact Measure.haarScalarFactor_pos_of_isHaarMeasure _ _

omit [LocallyCompactSpace P] [SecondCountableTopology P] in
theorem map_productHaar_eq_smul :
    Measure.map D (dp.prod dq) = productHaarScale D dp dq dg • dg := by
  let : (Measure.map D (dp.prod dq)).IsHaarMeasure := D.isHaarMeasure_map _
  exact Measure.isMulLeftInvariant_eq_smul _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (π : G →* (E →L[ℂ] E)) (hπ : ∀ x, Continuous fun g => π g x)
  (hnorm : ∀ g x, ‖π g x‖ = ‖x‖)

include hπ hnorm in
/-- The orbit integral of a factored test, multiplied by the product Haar scale, is the
iterated orbit integral of the two tests with the prescribed measures. -/
theorem productHaarScale_smul_integral (f : G → ℂ) (hf : Integrable f dg)
    (a : P → ℂ) (b : Q → ℂ) (hb : Integrable b dq)
    (hfac : ∀ p q, f (D (p, q)) = a p * b q) (x : E) :
    productHaarScale D dp dq dg • (∫ g, f g • π g x ∂dg) =
      ∫ p, a p • π (D (p, 1)) (∫ q, b q • π (D (1, q)) x ∂dq) ∂dp := by
  let e := D.toHomeomorph.toMeasurableEquiv
  let F (g : G) := f g • π g x
  have hF : Integrable F dg :=
    Langlands.Analysis.isometricActionIntegrand_integrable dg π hnorm
      (fun y => (hπ y).aestronglyMeasurable) f hf x
  have hmap : Measure.map e (dp.prod dq) = productHaarScale D dp dq dg • dg :=
    map_productHaar_eq_smul D dp dq dg
  have hprod : Integrable (fun z => F (e z)) (dp.prod dq) :=
    (integrable_map_equiv e F).mp (hmap ▸ hF.smul_measure_nnreal : _)
  have hbπ : Integrable (fun q => b q • π (D (1, q)) x) dq := by
    apply (hb.norm.mul_const ‖x‖).mono'
    · exact hb.aestronglyMeasurable.smul
        (((hπ x).comp (D.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun q => by rw [norm_smul, hnorm]
  change productHaarScale D dp dq dg • (∫ g, F g ∂dg) = _
  rw [← integral_smul_nnreal_measure, ← hmap, integral_map_equiv e, integral_prod _ hprod]
  congr 1
  funext p
  have hsplit (q : Q) : F (e (p, q)) =
      a p • π (D (p, 1)) (b q • π (D (1, q)) x) := by
    change f (D (p, q)) • π (D (p, q)) x = _
    have hD : D (p, q) = D (p, 1) * D (1, q) := by
      rw [← map_mul]
      simp
    rw [hfac, hD, map_mul, mul_smul]
    congr 1
    exact (map_smul (π (D (p, 1))) (b q) (π (D (1, q)) x)).symm
  simp only [hsplit]
  rw [integral_smul, ← (π (D (p, 1))).integral_comp_comm hbπ]

end Langlands.TraceFormula
