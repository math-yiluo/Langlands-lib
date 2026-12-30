import Langlands.TraceFormula.Ordinary.OutsideKernelPicture
import Langlands.Analysis.Local.CompactFactorizationRightModular

/-! # Right translation and the norm of scalar inducing sections -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.CompactFactorization
open scoped ENNReal NNReal

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  (I : IwasawaChart G M) (w : C(M, ℂ))

/-- Right translation of continuous functions. -/
def rightShift (g : G) : C(G, ℂ) →ₗ[ℂ] C(G, ℂ) where
  toFun φ := ⟨fun y => φ (y * g), by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup M] in
theorem rightShift_covariant (g : G) (φ : C(G, ℂ)) (hφ : Covariant I w φ) :
    Covariant I w (rightShift g φ) := by
  intro m u y
  change φ (I.i m * u.val * y * g) = w m * φ (y * g)
  rw [mul_assoc, hφ]

omit [IsTopologicalGroup G] [IsTopologicalGroup M] in
private theorem norm_restriction [MeasurableSpace G] [BorelSpace G]
    (dk : Measure I.K) [IsFiniteMeasure dk] (φ : C(G, ℂ)) :
    ‖restrictSection I dk φ‖ = ((∫⁻ k : I.K, ‖φ k.val‖ₑ ^ 2 ∂dk) ^ (1 / 2 : ℝ)).toReal := by
  have he : (restrictSection I dk φ : I.K → ℂ) =ᵐ[dk] fun k => φ k.val :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := dk) (𝕜 := ℂ)
      (φ.comp ⟨Subtype.val, continuous_subtype_val⟩)
  have hm : AEStronglyMeasurable (fun k : I.K => φ k.val) dk :=
    (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae he,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
  norm_num

private abbrev adjoint (m : M) : I.U ≃ₜ* I.U := I.ordinaryChart.adU m

private theorem adjoint_val (m : M) (u : I.U) :
    (adjoint I m u).val = I.i m * u.val * (I.i m)⁻¹ := by
  change ((Langlands.Endoscopy.TwistedSpace.ordinary G).chart (I.i m)).symm
    (I.i m * u.val) = _
  rw [Equiv.symm_apply_eq]
  change I.i m * u.val = I.i m * u.val * (I.i m)⁻¹ * I.i m
  group

private theorem right_coordinates (m : M) (u : I.U) (q : M × I.U) :
    I.leviHomeomorph q * I.leviHomeomorph (m, u) =
      I.leviHomeomorph (q.1 * m, (adjoint I m).symm q.2 * u) := by
  have h := adjoint_val I m ((adjoint I m).symm q.2)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  apply Subtype.ext
  simp only [Subgroup.coe_mul, IwasawaChart.leviHomeomorph_apply, map_mul]
  rw [h]
  group

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [LocallyCompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  (dm : Measure M) [dm.IsHaarMeasure] [dm.IsMulRightInvariant]
  (du : Measure I.U) [du.IsHaarMeasure] [du.IsMulRightInvariant]

include dm du in
/-- For unimodular factors the modular character of `P` is the Levi action modulus. -/
theorem modular_eq (m : M) (u : I.U) :
    modularCharacter (I.leviHomeomorph (m, u)) = I.ordinaryChart.modulus m := by
  let a := adjoint I m
  let r := fun v : I.U => a.symm v * u
  have hr : Measurable r := a.symm.continuous.measurable.mul_const _
  have hu : du.map r = mulEquivHaarChar a • du := by
    have h : du.map a.symm = mulEquivHaarChar a • du := by
      rw [mulEquivHaarChar_smul_eq_comap]
      exact a.toHomeomorph.toMeasurableEquiv.map_symm
    change du.map ((· * u) ∘ a.symm) = _
    have hm : Measurable a.symm := a.symm.continuous.measurable
    rw [← Measure.map_map (measurable_mul_const u) hm, h,
      Measure.map_smul _ (measurable_mul_const u).aemeasurable, map_mul_right_eq_self]
  let R := Prod.map (fun n => n * m) r
  have hR : Measurable R := (measurable_mul_const m).prodMap hr
  have hprod : (dm.prod du).map R = mulEquivHaarChar a • dm.prod du := by
    rw [← map_prod_map dm du (measurable_mul_const m) hr, map_mul_right_eq_self, hu,
      Measure.prod_smul_right]
  let dp := (dm.prod du).map I.leviHomeomorph
  have : dp.IsHaarMeasure := I.isHaarMeasure_levi dm du
  let p := I.leviHomeomorph (m,u)
  have hp : dp.map (· * p) = mulEquivHaarChar a • dp := by
    have he := I.leviHomeomorph.continuous.measurable
    have hcoord : (· * p) ∘ I.leviHomeomorph = I.leviHomeomorph ∘ R :=
      funext (right_coordinates I m u)
    unfold dp
    rw [Measure.map_map (measurable_mul_const p) he, hcoord, ← Measure.map_map he hR,
      hprod, Measure.map_smul _ he.aemeasurable]
  change modularCharacterFun p = mulEquivHaarChar a
  rw [modularCharacterFun_eq_haarScalarFactor dp]
  rw! [hp]
  simp [haarScalarFactor_smul]

variable (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (dk : Measure I.K) [dk.IsHaarMeasure]
  (hw : ∀ m, ‖w m‖₊ ^ 2 = I.ordinaryChart.modulus m)

include dm du dg hw in
theorem lintegral_rightShift (g : G) (φ : C(G, ℂ)) (hφ : Covariant I w φ) :
    (∫⁻ k : I.K, ‖φ (k.val * g)‖ₑ ^ 2 ∂dk) = ∫⁻ k : I.K, ‖φ k.val‖ₑ ^ 2 ∂dk := by
  have hf (y : G) : ∃ p : I.P, ∃ k ∈ I.K, I.P.subtype p * k = y := by
    obtain ⟨p,hp,k,hk,he⟩ := I.factor_P y
    exact ⟨⟨p,hp⟩, k, hk, he.symm⟩
  refine lintegral_compact_mul_right_of_modular_hom I.P.subtype
    I.isClosed_P.isClosedEmbedding_subtypeVal I.K I.compact hf dg dk
    (fun y => ‖φ y‖ₑ ^ 2) (by fun_prop) ?_ g
  intro p y
  obtain ⟨⟨m,u⟩,rfl⟩ := I.leviHomeomorph.surjective p
  change ‖φ (I.i m * u.val * y)‖ₑ ^ 2 = _
  rw [hφ, enorm_mul, mul_pow, modular_eq I dm du, ← hw, ENNReal.coe_pow]
  rfl

variable [IsFiniteMeasure dk]

include dm du dg hw in
theorem norm_rightShift (g : G) (φ : C(G, ℂ)) (hφ : Covariant I w φ) :
    ‖restrictSection I dk (rightShift g φ)‖ = ‖restrictSection I dk φ‖ := by
  rw [norm_restriction, norm_restriction]
  exact congrArg (fun t : ℝ≥0∞ => (t ^ (1 / 2 : ℝ)).toReal)
    (lintegral_rightShift I w dm du dg dk hw g φ hφ)

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
