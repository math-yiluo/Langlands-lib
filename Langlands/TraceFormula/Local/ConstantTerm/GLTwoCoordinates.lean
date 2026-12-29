import Langlands.Endoscopy.LieKernel.SplitMatrixTopology
import Langlands.TraceFormula.Local.ConstantTerm.GLTwo
import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm.GLTwo

open MeasureTheory Langlands.Endoscopy Langlands.HaarModulus.VectorFiltration
open scoped NNReal ENNReal Pointwise

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] in
lemma unipotent_inv (x : F) : (unipotent F x)⁻¹ = unipotent F (-x) := by
  apply Units.ext
  rfl

omit [IsTopologicalDivisionRing F] in
lemma unipotent_conj (t : Fˣ × Fˣ) (x : F) :
    diag F t * unipotent F x * (diag F t)⁻¹ = unipotent F ((↑(t.1 / t.2) : F) * x) := by
  apply Units.ext
  change Matrix.diagonal ![(t.1 : F), t.2] * !![1, x; 0, 1] *
    Matrix.diagonal ![((t.1⁻¹ : Fˣ) : F), (t.2⁻¹ : Fˣ)] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent, div_eq_mul_inv]
  ring

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] in
lemma unipotent_entry {g : GL (Fin 2) F} (h : g ∈ upper F) :
    unipotent F (g.val 0 1) = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent, h.1, h.2.1, h.2.2]

lemma continuous_unipotent : Continuous (unipotent F) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [unipotent] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [unipotent] <;> fun_prop

variable (I : IwasawaChart (GL (Fin 2) F) (Fˣ × Fˣ)) (hU : I.U = upper F)

/-- The upper unipotent coordinate with inverse given by the upper right entry. -/
def coordinateHomeo : F ≃ₜ I.U where
  toFun := coordinate F I hU
  invFun g := g.val.val 0 1
  left_inv _ := rfl
  right_inv g := Subtype.ext (unipotent_entry (by rw [← hU]; exact g.property))
  continuous_toFun := continuous_unipotent.subtype_mk _
  continuous_invFun := by fun_prop

variable (hi : I.i = diag F)

include hi in
theorem ad_coordinate (t : Fˣ × Fˣ) (x : F) :
    I.ordinaryChart.adU t (coordinate F I hU x) = coordinate F I hU ((↑(t.1 / t.2) : F) * x) := by
  apply Subtype.ext
  change (TwistedSpace.ordinary _).ad (I.i t) (unipotent F x) = _
  rw [hi]
  change ((TwistedSpace.ordinary _).chart (diag F t)).symm (diag F t * unipotent F x) =
    unipotent F _
  rw [Equiv.symm_apply_eq, ← unipotent_conj]
  change _ = _ * diag F t
  group

include hi in
theorem commutator_coordinate (t : Fˣ × Fˣ) (x : F) :
    I.ordinaryChart.commutator t (coordinate F I hU x) =
      coordinate F I hU ((1 - (t.2 : F) / t.1) * x) := by
  have h : (I.ordinaryChart.adU t).symm (coordinate F I hU x)⁻¹ =
      coordinate F I hU (-((t.2 : F) / t.1 * x)) := by
    apply (I.ordinaryChart.adU t).injective
    rw [ContinuousMulEquiv.apply_symm_apply, ad_coordinate I hU hi]
    apply Subtype.ext
    change (unipotent F x)⁻¹ = unipotent F _
    rw [unipotent_inv]
    congr 1
    simp only [Units.val_div_eq_div_val]
    field_simp
  unfold LeviChart.commutator
  rw [h]
  apply Subtype.ext
  change unipotent F _ * unipotent F x = unipotent F _
  rw [sub_mul, one_mul, sub_eq_neg_add]
  exact (LieKernel.SplitMatrix.unip_add (-((t.2 : F) / t.1 * x)) x).symm

variable [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

omit [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F] in
theorem coordinate_haar (dx : Measure F) [dx.IsAddHaarMeasure] :
    (dx.map (coordinate F I hU)).IsHaarMeasure := by
  let e : Multiplicative F ≃ₜ* I.U := {
    toHomeomorph := coordinateHomeo I hU
    map_mul' := fun x y => Subtype.ext (LieKernel.SplitMatrix.unip_add x.toAdd y.toAdd) }
  let : MeasurableSpace (Multiplicative F) := inferInstanceAs (MeasurableSpace F)
  have : BorelSpace (Multiplicative F) := ⟨BorelSpace.measurable_eq (α := F)⟩
  let μ : Measure (Multiplicative F) := dx
  have h : μ.IsHaarMeasure := {
    toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts dx)
    toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure dx)
    toIsMulLeftInvariant := ⟨fun x => measurePreserving_add_left dx x.toAdd |>.map_eq⟩ }
  exact ContinuousMulEquiv.isHaarMeasure_map μ e

/-- Multiplication by `a` in the upper root coordinate pushes Haar measure forward
by the reciprocal of the additive Haar scaling factor. -/
theorem coordinate_map (du : Measure I.U) [du.IsHaarMeasure] (g : I.U → I.U) (a : Fˣ)
    (hg : ∀ x, g (coordinate F I hU x) = coordinate F I hU ((a : F) * x)) :
    du.map g = (distribHaarChar F a)⁻¹ • du := by
  let dx : Measure F := Measure.addHaar
  let e := coordinateHomeo I hU
  have he : Continuous (coordinate F I hU) := e.continuous
  have hm : Measurable (fun x : F => (a : F) * x) :=
    (continuous_const.mul continuous_id).measurable
  have hcg : Continuous g := by
    have h : g = e ∘ (fun x : F => (a : F) * x) ∘ e.symm := by
      funext u
      obtain ⟨x, rfl⟩ := e.surjective u
      rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
      exact hg x
    rw [h]
    exact e.continuous.comp (continuous_const.mul e.symm.continuous)
  have hi' : (dx.map (coordinate F I hU)).IsHaarMeasure := coordinate_haar I hU dx
  have hd : (dx.map (coordinate F I hU)).map g =
      (distribHaarChar F a)⁻¹ • dx.map (coordinate F I hU) := by
    rw [Measure.map_map hcg.measurable he.measurable]
    have hh : g ∘ coordinate F I hU = coordinate F I hU ∘ (fun x => (a : F) * x) := funext hg
    have hm' : dx.map (fun x => (a : F) * x) = (distribHaarChar F a)⁻¹ • dx := by
      ext s hs
      rw [Measure.map_apply hm hs, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
      have hpre : (fun x => (a : F) * x) ⁻¹' s = a⁻¹ • s := by
        ext x
        rw [Set.mem_inv_smul_set_iff, Set.mem_preimage]
        rfl
      rw [hpre, ← distribHaarChar_mul dx a⁻¹ s, map_inv]
    rw [hh, ← Measure.map_map he.measurable hm, hm', Measure.map_smul _ he.measurable.aemeasurable]
  rw [Measure.isMulLeftInvariant_eq_smul du (dx.map (coordinate F I hU)),
    Measure.map_smul _ hcg.measurable.aemeasurable, hd, smul_comm]

include hi hU in
theorem modulus_eq (t : Fˣ × Fˣ) :
    I.ordinaryChart.modulus t = distribHaarChar F (t.1 / t.2) := by
  let du : Measure I.U := Measure.haar
  let A : I.U ≃ₜ* I.U := I.ordinaryChart.adU t
  have h := mulEquivHaarChar_smul_map du A
  rw [coordinate_map I hU du A _ (ad_coordinate I hU hi t), smul_smul] at h
  have h' := haar_smul_cancel du (h.trans (one_smul ℝ≥0 du).symm)
  have hn : 0 < distribHaarChar F (t.1 / t.2) := distribHaarChar_pos
  exact (mul_inv_eq_one₀ hn.ne').mp h'

include hi hU in
theorem jacobian_eq (t : Fˣ × Fˣ) (c : Fˣ) (hc : (c : F) = 1 - (t.2 : F) / t.1) :
    I.ordinaryChart.Jacobian t (distribHaarChar F c) := by
  have hn : 0 < distribHaarChar F c := distribHaarChar_pos
  refine ⟨hn, fun m du hdu => ?_⟩
  change Measure I.U at du
  change du.IsHaarMeasure at hdu
  have hm : (TwistedSpace.ordinary _).conj m t = t := by
    change m⁻¹ * t * m = t
    rw [mul_comm _ t, mul_assoc, inv_mul_cancel, mul_one]
  rw [hm, ← ENNReal.coe_inv hn.ne']
  refine (coordinate_map I hU du (I.ordinaryChart.commutator t) c ?_).trans ?_
  · intro x
    rw [hc]
    exact commutator_coordinate I hU hi t x
  rfl

omit [T2Space F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] in
theorem discriminant_eq (t : Fˣ × Fˣ) (c d : Fˣ)
    (hc : (c : F) = 1 - (t.2 : F) / t.1)
    (hd : (d : F) = ((t.1 : F) - t.2) ^ 2 / (t.1 * t.2)) :
    NNReal.sqrt (distribHaarChar F (t.1 / t.2)) * distribHaarChar F c =
      NNReal.sqrt (distribHaarChar F d) := by
  have he : d = t.1 / t.2 * c ^ 2 := by
    apply Units.ext
    rw [hd, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, hc]
    field_simp
  rw [he, map_mul, map_pow, NNReal.sqrt_mul, NNReal.sqrt_sq]

variable [MeasurableSpace (Fˣ × Fˣ)] [BorelSpace (Fˣ × Fˣ)]

include hi in
theorem integral_eq (dg : Measure (GL (Fin 2) F)) [dg.IsHaarMeasure]
    (dm : Measure (Fˣ × Fˣ)) [dm.IsHaarMeasure] (dx : Measure F) [dx.IsAddHaarMeasure]
    (dk : Measure I.K) [dk.IsHaarMeasure]
    (h : I.IsIwasawaMeasure dg dm ((dx.map (coordinate F I hU)).prod dk))
    (ω : GL (Fin 2) F →* ℂˣ) (f : GL (Fin 2) F → ℂ) (t : Fˣ × Fˣ) :
    I.ordinaryChart.constantTerm dg dm ω f t =
      (NNReal.sqrt (distribHaarChar F (t.1 / t.2)) : ℂ) * ∫ z : F × I.K,
        (ω z.2.val : ℂ) * f ((z.2.val)⁻¹ * (diag F t * unipotent F z.1) * z.2.val)
          ∂dx.prod dk := by
  have : SecondCountableTopology Fᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Fˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  have he := (iwasawaMeasure I dg dm).2.1 _ ⟨_, coordinate_haar I hU dx, dk,
    inferInstance, rfl⟩ h
  let e := (coordinateHomeo I hU).prodCongr (Homeomorph.refl I.K)
  have hm : I.radicalMeasure dg dm = (dx.prod dk).map e.toMeasurableEquiv := by
    rw [← he]
    have hr := Measure.map_prod_map dx dk (coordinateHomeo I hU).measurable measurable_id
    rw [Measure.map_id] at hr
    exact hr
  unfold LeviChart.constantTerm
  rw [modulus_eq I hU hi]
  change _ * (∫ z : I.U × I.K, (ω z.2.val : ℂ) *
    f (z.2.val⁻¹ * (I.i t * z.1.val) * z.2.val) ∂I.radicalMeasure dg dm) = _
  rw [hm, integral_map_equiv, hi]
  rfl

end Langlands.TraceFormula.Local.ConstantTerm.GLTwo
