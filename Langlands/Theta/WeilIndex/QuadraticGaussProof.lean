import Langlands.Theta.WeilIndex.QuadraticGaussStatement

/-! # Comparison of the Hilbert-symbol Gauss integral with the norm form -/

noncomputable section
open MeasureTheory Filter ValuativeRel
open scoped Topology NNReal
namespace Langlands.Theta
open UnitaryGroup HarmonicAnalysis LocalClassField

namespace QuadraticGauss
open Unitary.Internal Unitary.Internal.GaussNorm

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    {E : Type} [Field E] [Algebra F E] [TopologicalSpace E] [IsModuleTopology F E]
    [MeasurableSpace E] [BorelSpace E] {c : E →ₐ[F] E} {δ : E}

private def coset (ν : Measure E) (a : Fˣ) : Measure F :=
  distribHaarChar F a • ν.map (fun z => (a : F) * Algebra.norm F z)

private theorem finite_coset (hE : IsQuadraticInvolution c δ) (ν : Measure E)
    [ν.IsAddHaarMeasure] (a : Fˣ) : IsFiniteMeasureOnCompacts (coset ν a) := by
  have := hE.finite
  have := IsModuleTopology.isTopologicalAddGroup F E
  have := hE.t2Space
  have := locallyCompactSpace_of_finiteDimensional F E
  have hm : Measurable fun z : E => (a : F) * Algebra.norm F z :=
    (continuous_const.mul hE.continuous_norm).measurable
  have : IsFiniteMeasureOnCompacts (ν.map (fun z => (a : F) * Algebra.norm F z)) :=
    ⟨fun K hK => by
      obtain ⟨s, hs⟩ := exists_cball_of_isCompact hK
      obtain ⟨L, hL, h1, -⟩ := exists_addSubgroup_norm_mem_valuationBall' hE (a⁻¹ * s)
      rw [Measure.map_apply hm hK.measurableSet]
      refine lt_of_le_of_lt (measure_mono ?_) (h1.measure_lt_top (μ := ν))
      intro z hz
      rw [hL]
      exact (mul_mem_cball_iff a s _).mp (hs hz)⟩
  exact IsFiniteMeasureOnCompacts.smul_nnreal _ _

/-- Retain the measure identity behind `Cancel.gauss_cancel` before integrating. -/
private theorem coset_sum (hE : IsQuadraticInvolution c δ) (μ : Measure F) [μ.IsAddHaarMeasure]
    (ν : Measure E) [ν.IsAddHaarMeasure] (t : Fˣ)
    (ht : t ∉ (Units.map (Algebra.norm F : E →* F)).range) :
    ∃ r : ℝ≥0, coset ν (1 : Fˣ) + coset ν t = r • μ := by
  have := hE.finite
  have := hE.isTopologicalRing
  have := hE.t2Space
  have := hE.isGalois
  have := IsModuleTopology.isTopologicalAddGroup F E
  have := locallyCompactSpace_of_finiteDimensional F E
  have := Cancel.punctured_neBot F
  have := IsModuleTopology.toContinuousSMul F E
  have : (𝓝[≠] (0 : E)).NeBot := Module.punctured_nhds_neBot F E 0
  have hν0 : ν {0} = 0 := measure_singleton 0
  have hm : ∀ a : F, Measurable fun z : E => a * Algebra.norm F z := fun _ =>
    (continuous_const.mul hE.continuous_norm).measurable
  let m : Fˣ → Measure F := fun a => ν.map fun z : E => (a : F) * Algebra.norm F z
  let n : Fˣ → Measure F := fun a => distribHaarChar F a • m a
  have hn0 : ∀ a, n a {0} = 0 := fun a => by
    have : (fun z : E => (a : F) * Algebra.norm F z) ⁻¹' {0} = {0} := by
      ext z; simp [Algebra.norm_eq_zero_iff]
    simp only [n, m, Measure.smul_apply]
    rw [Measure.map_apply (hm a) (measurableSet_singleton 0), this, hν0, smul_zero]
  have hn1 : ∀ (a : Fˣ) (b : Fˣ),
      b ∈ (Units.map (Algebra.norm F : E →* F)).range → n (b * a) = n a := by
    rintro a _ ⟨w, rfl⟩
    have h1 := map_mul_left_addHaar_algebra (F := F) ν w
    have h2 : m (Units.map (Algebra.norm F : E →* F) w * a) =
        (ν.map fun x => (w : E) * x).map fun z : E => (a : F) * Algebra.norm F z := by
      rw [Measure.map_map (hm a) (measurable_const_mul _)]
      simp only [m]
      congr 1
      funext z
      simp only [Units.val_mul, Units.coe_map, Function.comp, map_mul]
      ring
    simp only [n]
    rw [h2, h1, Measure.map_smul, smul_smul, map_mul, mul_right_comm,
      mul_inv_cancel₀ (distribHaarChar_pos).ne', one_mul]
    exact (hm a).aemeasurable
  have hn2 : ∀ a u : Fˣ,
      (n a).map (fun x => (u : F) * x) = (distribHaarChar F u)⁻¹ • n (u * a) := by
    intro a u
    simp only [n, m]
    rw [Measure.map_smul, Measure.map_map (measurable_const_mul _) (hm a), smul_smul, map_mul,
      inv_mul_cancel_left₀ (distribHaarChar_pos).ne']
    · congr 2
      funext z
      simp [mul_assoc]
    · exact (measurable_const_mul _).aemeasurable
  have hhom : ∀ u : Fˣ,
      (n 1 + n t).map (fun x => (u : F) * x) = (distribHaarChar F u)⁻¹ • (n 1 + n t) := by
    intro u
    rw [Measure.map_add _ _ (measurable_const_mul _), hn2, hn2, ← smul_add]
    congr 1
    by_cases hu : u ∈ (Units.map (Algebra.norm F : E →* F)).range
    · rw [hn1 _ _ hu, hn1 _ _ hu]
    · have h1 := LocalClassField.mul_mem_range_norm_of_finrank_eq_two hE.finrank_eq_two hu ht
      have h2 := LocalClassField.mul_mem_range_norm_of_finrank_eq_two hE.finrank_eq_two ht ht
      have h3 := hn1 1 _ h1
      have h4 := hn1 t _ (mul_mem h1 (inv_mem h2))
      rw [mul_one] at h3
      have h5 : u * t * (t * t)⁻¹ * t = u * 1 := by group
      rw [h5] at h4
      rw [h3, h4, add_comm]
  have : IsFiniteMeasureOnCompacts (n 1) := finite_coset hE ν (1 : Fˣ)
  have : IsFiniteMeasureOnCompacts (n t) := finite_coset hE ν t
  have : IsFiniteMeasureOnCompacts (n 1 + n t) := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  exact eq_smul_addHaar_of_map_mul_left μ (n 1 + n t)
    (by rw [Measure.add_apply, hn0, hn0, add_zero]) hhom

private theorem sign_on_coset (hE : IsQuadraticInvolution c δ) (ν : Measure E)
    [ν.IsAddHaarMeasure] (ψ : UnitaryAdditiveCharacter F) (g : F → ℂ) (hg : Measurable g)
    (hg' : ∀ x : Fˣ, g x = normSign E x * ψ.complex x) (u : Fˣ) :
    g =ᵐ[coset ν u] fun x => normSign E u * ψ.complex x := by
  have := hE.finite
  have := hE.isTopologicalRing
  have := hE.t2Space
  have := IsModuleTopology.isTopologicalAddGroup F E
  have := locallyCompactSpace_of_finiteDimensional F E
  have := Cancel.punctured_neBot F
  have := IsModuleTopology.toContinuousSMul F E
  have : (𝓝[≠] (0 : E)).NeBot := Module.punctured_nhds_neBot F E 0
  have hm : Measurable fun z : E => (u : F) * Algebra.norm F z :=
    (continuous_const.mul hE.continuous_norm).measurable
  have hset : MeasurableSet {x | ¬g x = normSign E u * ψ.complex x} :=
    (measurableSet_eq_fun hg (measurable_const.mul ψ.continuous_complex.measurable)).compl
  rw [EventuallyEq, ae_iff, coset, Measure.smul_apply, Measure.map_apply hm hset]
  suffices ν ((fun z : E => (u : F) * Algebra.norm F z) ⁻¹'
      {x | ¬g x = normSign E u * ψ.complex x}) = 0 by rw [this, smul_zero]
  refine measure_mono_null ?_ (measure_singleton (0 : E))
  intro z hz
  by_contra h
  let w : Eˣ := Units.mk0 z h
  let b := Units.map (Algebra.norm F : E →* F) w
  have hb : normSign E b = 1 := by rw [normSign, ite_eq_left ⟨w, rfl⟩]
  apply hz
  change g (↑(u * b) : F) = normSign E u * ψ.complex (↑(u * b) : F)
  rw [hg', normSign_mul hE, hb, mul_one]

private theorem integral_comparison (hE : IsQuadraticInvolution c δ) (μ : Measure F)
    [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] (ψ : UnitaryAdditiveCharacter F)
    (g : F → ℂ) (hg : Measurable g) (hg' : ∀ x : Fˣ, g x = normSign E x * ψ.complex x)
    (t : Fˣ) (ht : normSign E t = -1) :
    ∃ r : ℝ≥0, ∀ s : Fˣ, (∫ x in valuationBall s, ψ.complex x ∂μ) = 0 →
      (r : ℂ) * (∫ x in valuationBall s, g x ∂μ) =
        2 * ∫ z in {z : E | Algebra.norm F z ∈ valuationBall s}, ψ.complex (Algebra.norm F z) ∂ν := by
  have ht' : t ∉ (Units.map (Algebra.norm F : E →* F)).range := by
    intro h
    rw [normSign, ite_eq_left h] at ht
    norm_num at ht
  obtain ⟨r, hr⟩ := coset_sum hE μ ν t ht'
  refine ⟨r, fun s hs => ?_⟩
  have := finite_coset hE ν (1 : Fˣ)
  have := finite_coset hE ν t
  have hB := isCompact_valuationBall s
  have hi (u : Fˣ) : IntegrableOn ψ.complex (valuationBall s) (coset ν u) := by
    have := finite_coset hE ν u
    exact ψ.continuous_complex.continuousOn.integrableOn_compact hB
  have hp := ae_restrict_of_ae (μ := coset ν (1 : Fˣ)) (s := valuationBall s)
    (sign_on_coset hE ν ψ g hg hg' 1)
  have hn := ae_restrict_of_ae (μ := coset ν t) (s := valuationBall s)
    (sign_on_coset hE ν ψ g hg hg' t)
  have h1 : normSign E (1 : Fˣ) = 1 := by rw [normSign, ite_eq_left (one_mem _)]
  simp only [h1, one_mul] at hp
  simp only [ht, neg_one_mul] at hn
  have hz : ∫ x in valuationBall s, ψ.complex x ∂(coset ν (1 : Fˣ) + coset ν t) = 0 := by
    rw [hr, Measure.restrict_smul, integral_smul_nnreal_measure, hs, smul_zero]
  rw [Measure.restrict_add, integral_add_measure (hi 1) (hi t)] at hz
  have he : (∫ x in valuationBall s, g x ∂(coset ν (1 : Fˣ) + coset ν t)) =
      (r : ℂ) * (∫ x in valuationBall s, g x ∂μ) := by
    rw [hr, Measure.restrict_smul, integral_smul_nnreal_measure]
    rfl
  have him : (∫ x in valuationBall s, ψ.complex x ∂(coset ν (1 : Fˣ))) =
      ∫ z in {z : E | Algebra.norm F z ∈ valuationBall s}, ψ.complex (Algebra.norm F z) ∂ν := by
    simp only [coset, map_one, one_smul, Units.val_one, one_mul]
    exact setIntegral_map hB.measurableSet ψ.continuous_complex.aestronglyMeasurable
      hE.continuous_norm.measurable.aemeasurable
  rw [← he, Measure.restrict_add, integral_add_measure ((hi 1).congr (Filter.EventuallyEq.symm hp))
    ((hi t).neg.congr (Filter.EventuallyEq.symm hn)), integral_congr_ae hp, integral_congr_ae hn,
    integral_neg, ← him]
  linear_combination -hz

private theorem stable_norm_integral (hE : IsQuadraticInvolution c δ) (μ : Measure F)
    [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] (ψ : UnitaryAdditiveCharacter F)
    (g : F → ℂ) (hg : Measurable g) (hg' : ∀ x : Fˣ, g x = normSign E x * ψ.complex x)
    (t : Fˣ) (ht : normSign E t = -1) :
    ∃ r : ℝ, 0 < r ∧ ∃ s₀ : Fˣ, ∀ s : Fˣ, (s₀ : F) ∈ valuationBall s →
      ∫ x in valuationBall s, g x ∂μ =
        (r : ℂ) * weilIndex (fun z : E => ψ.complex (Algebra.norm F z)) := by
  have := hE.finite
  have := IsModuleTopology.isTopologicalAddGroup F E
  have := hE.t2Space
  have := locallyCompactSpace_of_finiteDimensional F E
  have := secondCountableTopology_of_finiteDimensional F E
  have := compactOpenExhaustion_of_finiteDimensional F E
  let f : E → ℂ := fun z => ψ.complex (Algebra.norm F z)
  have hf : IsCharacterOfSecondDegree f := by
    simpa only [f, Units.val_one, one_mul] using isCharacterOfSecondDegree_mul_norm
      hE ψ.continuous_complex ψ.norm_complex ψ.complex_ne_one (1 : Fˣ)
  obtain ⟨M, hMc, hMo, hM⟩ := hf.exists_addSubgroup_eq_one
  obtain ⟨u, hu⟩ := exists_cball_of_isCompact
    ((hf.isCompact_annihilator hMc hMo).image hE.continuous_norm)
  obtain ⟨v, hv⟩ := exists_setIntegral_setOf_valuation_le_eq_zero μ ψ.complex_ne_one
  obtain ⟨s₀, hs₁, hs₂⟩ := exists_cball_sup u v
  obtain ⟨r, hr⟩ := integral_comparison hE μ ν ψ g hg hg' t ht
  let d := Real.sqrt (bicharacterFourierConstant ν (secondDegreeBicharacter f))
  have hd : 0 < d := Real.sqrt_pos.mpr (bicharacterFourierConstant_pos _ _)
  have he (s : Fˣ) (hs : (s₀ : F) ∈ valuationBall s) :
      (r : ℂ) * (∫ x in valuationBall s, g x ∂μ) = 2 * ((d : ℂ) * weilIndex f) := by
    have hsub : valuationBall s₀ ⊆ valuationBall s := by
      intro x hx
      change valuation F x ≤ valuation F (s₀ : F) at hx
      change valuation F (s₀ : F) ≤ valuation F (s : F) at hs
      exact hx.trans hs
    obtain ⟨L, hL, hLc, hLo⟩ := exists_addSubgroup_norm_mem_valuationBall' hE s
    have hi := setIntegral_eq_weilIndex hf ν hMc hMo hM hLc hLo (by
      rw [hL]
      intro z hz
      exact hsub (hs₁ (hu ⟨z, hz, rfl⟩)))
    rw [hL] at hi
    rw [hr s (hv s (hsub (hs₂ (show (v : F) ∈ valuationBall v from le_refl (valuation F (v : F))))))]
    exact congrArg (fun z : ℂ => 2 * z) hi
  have hr0 : (r : ℂ) ≠ 0 := by
    intro h
    have hbad := he s₀ (le_refl (valuation F (s₀ : F)))
    rw [h, zero_mul] at hbad
    exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') (weilIndex_ne_zero hf))) hbad.symm
  have hrp : 0 < (r : ℝ) := lt_of_le_of_ne r.property (by
    intro h
    exact hr0 (by exact_mod_cast h.symm))
  refine ⟨2 * d / r, by positivity, s₀, fun s hs => ?_⟩
  apply mul_left_cancel₀ hr0
  rw [he s hs, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  change 2 * ((d : ℂ) * weilIndex f) = (r : ℂ) * (2 * d / r * weilIndex f)
  field_simp

open WeilIndex.Internal in
omit [MeasurableSpace F] [BorelSpace F] in
private theorem norm_index (ψ : UnitaryAdditiveCharacter F) (a : Fˣ)
    [TopologicalSpace (QuadraticAlgebra F (a : F) 0)]
    [IsModuleTopology F (QuadraticAlgebra F (a : F) 0)] :
    weilIndex (fun z : QuadraticAlgebra F (a : F) 0 => ψ.complex (Algebra.norm F z)) =
      weilIndexOne ψ / weilIndexOne (ψ.scale a) := by
  let E := QuadraticAlgebra F (a : F) 0
  have := IsModuleTopology.isTopologicalAddGroup F E
  have := locallyCompactSpace_of_finiteDimensional F E
  have := secondCountableTopology_of_finiteDimensional F E
  have := compactOpenExhaustion_of_finiteDimensional F E
  have := t2Space_of_finiteDimensional F E
  let b : Fin 2 → Fˣ := ![1, -a]
  let T := linearEquivToContinuousAddEquiv (QuadraticAlgebra.linearEquivTuple (a : F) 0)
  have h := weilIndex_comp_addEquiv (isCharacterOfSecondDegree_diagonal ψ b) T
  have he : (fun z : E => ψ.complex (Algebra.norm F z)) =
      fun z => ψ.complex (∑ i, (b i : F) * T z i ^ 2) := by
    funext z
    rw [algebra_norm_quadraticAlgebra, Fin.sum_univ_two, linearEquivToContinuousAddEquiv_apply,
      QuadraticAlgebra.linearEquivTuple_apply]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_neg, Units.val_one]
    congr 1
    ring
  rw [he, h, weilIndex_diagonal, Fin.prod_univ_two]
  change weilIndexOne (ψ.scale 1) * weilIndexOne (ψ.scale (-a)) = _
  rw [UnitaryAdditiveCharacter.scale_one, weilIndexOne_scale_neg, div_eq_mul_inv]

end QuadraticGauss
open QuadraticGauss

theorem quadraticGauss : QuadraticGaussStatement := by
  classical
  intro F _ _ _ _ _ _ _ μ _ ψ a ha g hg hg'
  have : Fact (¬ IsSquare (a : F)) := ⟨ha⟩
  let E := QuadraticAlgebra F (a : F) 0
  let _ : TopologicalSpace E := moduleTopology F E
  have : IsModuleTopology F E := ⟨rfl⟩
  have hE := isQuadraticInvolution_quadraticAlgebraConj (F := F) a.ne_zero
  have : IsGalois F E := hE.isGalois
  have hd : (QuadraticAlgebra.omega : E) * QuadraticAlgebra.omega = algebraMap F E a := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have : FiniteDimensional F E := hE.finite
  have := IsModuleTopology.isTopologicalAddGroup F E
  have := locallyCompactSpace_of_finiteDimensional F E
  have := t2Space_of_finiteDimensional F E
  borelize E
  obtain ⟨t, ht⟩ := exists_hilbertSymbol_eq_neg_one ha
  have ht' : normSign E t = -1 := by rw [normSign_eq_hilbertSymbol hE hd, ht]; simp
  have hg'' : ∀ x : Fˣ, g x = normSign E x * ψ.complex x := fun x => by
    rw [normSign_eq_hilbertSymbol hE hd, hg']
  have h := stable_norm_integral hE μ Measure.addHaar ψ g hg hg'' t ht'
  rw [norm_index] at h
  exact h

end Langlands.Theta
