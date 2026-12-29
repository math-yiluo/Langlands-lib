import Langlands.TraceFormula.Local.ConstantTerm.FieldRationalBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Rat

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm.GLTwo

open Langlands.AlgebraicGeometry.PointTopology

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
  [T2Space F] [LocallyCompactSpace F]

private theorem extend_rat [CharZero F] (hc : Continuous (Rat.castHom F)) :
    ∃ f : ℝ →+* F, Continuous f := by
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace F := IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace F
  have hu : UniformContinuous (Rat.castHom F) := uniformContinuous_addMonoidHom_of_continuous hc
  have hi : IsUniformInducing (Rat.castHom ℝ) := Rat.isUniformEmbedding_coe_real.isUniformInducing
  have hd : DenseRange (Rat.castHom ℝ) := Rat.denseRange_cast
  exact ⟨IsDenseInducing.extendRingHom hi hd hu,
    (uniformContinuous_uniformly_extend hi hd hu).continuous⟩

private theorem real_or_complex_of_hom (f : ℝ →+* F) (hf : Continuous f) :
    (∃ e : ℝ ≃+* F, Continuous e) ∨ (∃ e : ℂ ≃+* F, Continuous e) := by
  let : Algebra ℝ F := f.toAlgebra
  let : ContinuousSMul ℝ F := ⟨show Continuous (fun p : ℝ × F => f p.1 * p.2) from
    (hf.comp continuous_fst).mul continuous_snd⟩
  let : FiniteDimensional ℝ F := FiniteDimensional.of_locallyCompactSpace ℝ
  rcases Real.nonempty_algEquiv_or F with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl ⟨e.symm.toRingEquiv, e.symm.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional⟩
  · exact Or.inr ⟨e.symm.toRingEquiv, e.symm.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional⟩

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

private theorem rat_continuous [CharZero F] (hnd : ¬ DiscreteTopology F)
    (hu : ∀ D : ℝ≥0, ∃ n : ℕ, D < scale (n : F)) {D : ℝ≥0}
    (hD : ∀ m n : ℕ, m ≤ n → scale (m : F) ≤ D * scale (n : F)) :
    Continuous (Rat.castHom F) := by
  apply continuous_of_tendsto_nhds_zero
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨S, hS, hs⟩ := scale_compact_bound hnd D
  obtain ⟨a, ha, ht⟩ := exists_ne_zero_tendsto_pow_zero hnd
  obtain ⟨k, hk⟩ := (ht.eventually (compact_mul_small hS hU)).exists
  let t := a ^ k
  have ht0 : t ≠ 0 := pow_ne_zero _ ha
  have hp : 0 < scale t := pos_iff_ne_zero.mpr ((map_ne_zero (scale (F := F))).mpr ht0)
  obtain ⟨n, hn⟩ := hu (scale t)⁻¹
  have hnt : 1 ≤ scale (n : F) * scale t := (inv_lt_iff_one_lt_mul₀ hp).mp hn |>.le
  have hc : Continuous (fun q : ℚ => |q * n|) := by fun_prop
  have he : ∀ᶠ q : ℚ in 𝓝 0, |q * n| < 1 := hc.continuousAt.eventually
    (gt_mem_nhds (by simp))
  filter_upwards [he] with q hq
  have h := scale_rat_bound hD (q * n) hq.le
  rw [Rat.cast_mul, Rat.cast_natCast, map_mul] at h
  have hq' : scale ((q : F) / t) ≤ D := by
    rw [map_div₀, div_le_iff₀ hp]
    calc
      _ ≤ scale (q : F) * (scale (n : F) * scale t) := le_mul_of_one_le_right (by positivity) hnt
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  change (q : F) ∈ U
  simpa only [show a ^ k = t from rfl, mul_div_cancel₀ _ ht0] using hk _ (hs _ hq')

theorem real_or_complex (hnd : ¬ DiscreteTopology F)
    (hu : ∀ D : ℝ≥0, ∃ n : ℕ, D < scale (n : F)) :
    (∃ e : ℝ ≃+* F, Continuous e) ∨ (∃ e : ℂ ≃+* F, Continuous e) := by
  obtain ⟨D, hD⟩ := scale_nat_compare hnd hu
  let : CharZero F := charZero_of_compare hD
  obtain ⟨f, hf⟩ := extend_rat (rat_continuous hnd hu hD)
  exact real_or_complex_of_hom f hf

end Langlands.TraceFormula.Local.ConstantTerm.GLTwo
