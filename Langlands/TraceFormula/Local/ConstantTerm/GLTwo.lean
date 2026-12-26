import Langlands.TraceFormula.Local.ConstantTerm.Ordinary
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! # The constant term for split `GL₂` and its diagonal Levi subgroup -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm.GLTwo

open MeasureTheory Langlands.Endoscopy
open scoped NNReal ENNReal

universe u

variable (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]

instance locallyCompactSpaceMatrix [LocallyCompactSpace F] :
    LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))

instance secondCountableMatrix [SecondCountableTopology F] :
    SecondCountableTopology (Matrix (Fin 2) (Fin 2) F) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → F))

instance secondCountableMatrixOp [SecondCountableTopology F] :
    SecondCountableTopology (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology

instance secondCountableGL [SecondCountableTopology F] :
    SecondCountableTopology (GL (Fin 2) F) :=
  Units.isEmbedding_embedProduct.secondCountableTopology

/-- The diagonal embedding `(a, b) ↦ diag(a, b)` of the split torus `M = GL₁ × GL₁`. -/
def diag : Fˣ × Fˣ →ₜ* GL (Fin 2) F where
  toFun t := ⟨Matrix.diagonal ![(t.1 : F), t.2], Matrix.diagonal ![((t.1⁻¹ : Fˣ) : F), (t.2⁻¹ : Fˣ)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by ext i j; fin_cases i <;> fin_cases j <;> simp
  continuous_toFun := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      fin_cases i
      · exact Units.continuous_val.comp continuous_fst
      · exact Units.continuous_val.comp continuous_snd
    · refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      fin_cases i
      · exact Units.continuous_coe_inv.comp continuous_fst
      · exact Units.continuous_coe_inv.comp continuous_snd

/-- The upper triangular unipotent subgroup `{[[1, x], [0, 1]]}`. -/
def upper : Subgroup (GL (Fin 2) F) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at *
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    have e (i j : Fin 2) : ((g * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
        (1 : Matrix (Fin 2) (Fin 2) F) i j := by rw [mul_inv_cancel, Units.val_one]
    have e' (i j : Fin 2) : ((g⁻¹ * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
        (1 : Matrix (Fin 2) (Fin 2) F) i j := by rw [inv_mul_cancel, Units.val_one]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e e'
    have h10 := e 1 0
    have h11 := e 1 1
    have h00 := e' 0 0
    simp [hg.1, hg.2.1, hg.2.2] at h10 h11 h00
    exact ⟨by simpa using h00, by simpa using h10, by simpa using h11⟩

/-- The matrix `[[1, x], [0, 1]]`. -/
def unipotent (x : F) : GL (Fin 2) F :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The coordinate `x ↦ [[1, x], [0, 1]]` of the radical of an Iwasawa chart whose radical is
`upper F`. -/
def coordinate {M : Type*} [Group M] [TopologicalSpace M] (I : IwasawaChart (GL (Fin 2) F) M)
    (hU : I.U = upper F) (x : F) : I.U :=
  ⟨unipotent F x, hU ▸ (by simp [upper, unipotent] : unipotent F x ∈ upper F)⟩

/-- The explicit check for split `GL₂` over a locally compact field `F`, with absolute value
`|a| = distribHaarChar F a`, the diagonal Levi subgroup and the upper triangular radical:

* if `F` is not discrete (so that `F` is a local field), an Iwasawa chart with these `i` and `U`
  exists;
* for every such chart and every compact `K`, the modulus of the untwisted Levi chart at
  `t = diag(a, b)` is `|a / b|`;
* for `a ≠ b`, the Jacobian of the commutator map at `t` is `|1 - b / a|`, and
  `δ_P(t)^{1/2} |1 - b / a| = |(a - b)² / (a b)|^{1/2} = |D^G(t)|^{1/2}`;
* for an additive Haar measure `dx` on `F` and a Haar measure `dk` on `K` such that the image of
  `dx` under `x ↦ [[1, x], [0, 1]]`, times `dk`, satisfies the Iwasawa formula, the constant term
  is `f_M(t) = |a / b|^{1/2} ∫_{F × K} ω(k) f(k⁻¹ t [[1, x], [0, 1]] k) dx dk`. -/
def GLTwoStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
    [LocallyCompactSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
    [MeasurableSpace (Fˣ × Fˣ)] [BorelSpace (Fˣ × Fˣ)],
    (¬ DiscreteTopology F →
      ∃ I : IwasawaChart (GL (Fin 2) F) (Fˣ × Fˣ), I.i = diag F ∧ I.U = upper F) ∧
    ∀ I : IwasawaChart (GL (Fin 2) F) (Fˣ × Fˣ), I.i = diag F → ∀ hU : I.U = upper F,
      (∀ t : Fˣ × Fˣ, I.ordinaryChart.modulus t = distribHaarChar F (t.1 / t.2)) ∧
      (∀ t : Fˣ × Fˣ, ∀ h : (t.1 : F) ≠ t.2,
        I.ordinaryChart.Jacobian t
          (distribHaarChar F (Units.mk0 (1 - (t.2 : F) / t.1)
            (sub_ne_zero.2 (fun e => h ((div_eq_one_iff_eq t.1.ne_zero).1 e.symm).symm)))) ∧
        NNReal.sqrt (I.ordinaryChart.modulus t) *
            distribHaarChar F (Units.mk0 (1 - (t.2 : F) / t.1)
              (sub_ne_zero.2 (fun e => h ((div_eq_one_iff_eq t.1.ne_zero).1 e.symm).symm))) =
          NNReal.sqrt (distribHaarChar F
            (Units.mk0 (((t.1 : F) - t.2) ^ 2 / (t.1 * t.2))
              (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 h)) (mul_ne_zero t.1.ne_zero t.2.ne_zero))))) ∧
      ∀ (dg : Measure (GL (Fin 2) F)) [dg.IsHaarMeasure] (dm : Measure (Fˣ × Fˣ))
        [dm.IsHaarMeasure] (dx : Measure F) [dx.IsAddHaarMeasure] (dk : Measure I.K)
        [dk.IsHaarMeasure],
        I.IsIwasawaMeasure dg dm ((dx.map (coordinate F I hU)).prod dk) →
        ∀ (ω : GL (Fin 2) F →* ℂˣ) (f : GL (Fin 2) F → ℂ) (t : Fˣ × Fˣ),
          I.ordinaryChart.constantTerm dg dm ω f t =
            (NNReal.sqrt (distribHaarChar F (t.1 / t.2)) : ℂ) * ∫ z : F × I.K,
              (ω z.2.val : ℂ) * f ((z.2.val)⁻¹ * (diag F t * unipotent F z.1) * z.2.val)
                ∂dx.prod dk

end Langlands.TraceFormula.Local.ConstantTerm.GLTwo
