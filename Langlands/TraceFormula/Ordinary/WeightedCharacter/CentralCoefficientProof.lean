import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralProjectionSquareIntegrable
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TestFunctions

/-! # Bounds and descent for the central coefficient integral -/

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported NNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (nu CompactOpenSubgroup norm_le_of_nu continuous_out_of_invariant)

universe u

private theorem continuous_of_nu_bound {G : Type u} [Group G] [TopologicalSpace G]
    {C : Subgroup G} {ζ : C →* Circle} {Ξ σ : G → ℝ}
    (L : CentralSchwartz Ξ σ C ζ →ₗ[ℂ] ℂ) (r A : ℝ) (hA : 0 ≤ A)
    (h : ∀ f : CentralSchwartz Ξ σ C ζ, ‖L f‖ ≤ (nu Ξ σ r f).toReal * A) :
    Continuous L := by
  classical
  rw [CentralSchwartz.continuous_iff_continuous_comp]
  intro K
  refine WithSeminorms.continuous_normedSpace_rng ℂ (CentralSchwartz.Level.withSeminorms K)
    (L.comp (CentralSchwartz.ofLevel K)) ⟨{r}, ⟨A, hA⟩, ?_⟩
  rw [Finset.sup_singleton]
  intro f
  change ‖L (CentralSchwartz.ofLevel K f)‖ ≤ A * (nu Ξ σ r f).toReal
  rw [mul_comm]
  exact h _

private theorem integral_on_lift {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {C : Subgroup G} (ζ : C →* Circle) [MeasurableSpace (LeftQuotient C)]
    {μ : Measure G} {μC : Measure C} [Measure.IsMulRightInvariant μC]
    {ν : Measure (LeftQuotient C)} (hν : IsCompatible C μ μC ν)
    {a : G → ℂ} (ha : Continuous a)
    (he : ∀ (z : C) g, a (z.val * g) = (ζ z : ℂ) * a g) (F : C_c(G, ℂ)) :
    (∫ q : LeftQuotient C, CentralLift.project μC ζ F q.out * a q.out ∂ν) =
      ∫ g, F g * a g ∂μ := by
  rw [← hν.integral_formula (fun g => F g * a g) (F.continuous.mul ha) F.hasCompactSupport.mul_right]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  conv_rhs => rw [← Quotient.out_eq q, quotientAverage_mk]
  change (∫ z : C, F (z.val * q.out) * (ζ z : ℂ) ∂μC) * a q.out =
    (∫ z : C, F (z.val * q.out) * a (z.val * q.out) ∂μC)
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [he, mul_assoc]

theorem centralCoefficient : CentralCoefficientStatement.{u} := by
  intro G _ _ _ _ _ _ C ζ Ξ σ hΞ hσ _ _ ν r B hi a M ha he hM hb
  let P (f : CentralSchwartz Ξ σ C ζ) (q : LeftQuotient C) := f q.out * a q.out
  have htest (f : CentralSchwartz Ξ σ C ζ) :
      Continuous (f : G → ℂ) ∧ nu Ξ σ r f ≠ ⊤ := by
    obtain ⟨K, hK⟩ := CentralSchwartz.mem_submodule_iff.mp f.coe_mem
    exact ⟨hK.1.1.isLocallyConstant.continuous, (hK.1.2 r).ne⟩
  have hpc (f : CentralSchwartz Ξ σ C ζ) : Continuous (P f) := by
    refine continuous_out_of_invariant ((htest f).1.mul ha) fun z g => ?_
    simp only [Pi.mul_apply]
    rw [he, ← mul_assoc, mul_comm (f (z.val * g)), f.isEquivariant.mul_left]
  have hbound (f : CentralSchwartz Ξ σ C ζ) (q : LeftQuotient C) :
      ‖P f q‖ ≤ (nu Ξ σ r f).toReal * M * B q := by
    rw [show P f q = f q.out * a q.out from rfl, norm_mul]
    refine le_trans (mul_le_mul (norm_le_of_nu hΞ hσ (htest f).2 q.out) (hb q.out)
      (norm_nonneg _) ((norm_nonneg _).trans (norm_le_of_nu hΞ hσ (htest f).2 q.out))) ?_
    dsimp [B]
    exact le_of_eq (by ring)
  have hint (f : CentralSchwartz Ξ σ C ζ) : Integrable (P f) ν :=
    (hi.const_mul ((nu Ξ σ r f).toReal * M)).mono' (hpc f).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbound f))
  let L : CentralSchwartz Ξ σ C ζ →ₗ[ℂ] ℂ :=
    { toFun f := ∫ q, P f q ∂ν
      map_add' := by
        intro f g
        rw [← integral_add (hint f) (hint g)]
        simp only [P, CentralSchwartz.coe_add, Pi.add_apply, add_mul]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← integral_smul]
        simp only [P, CentralSchwartz.coe_smul, Pi.smul_apply, smul_mul_assoc] }
  have hest (f : CentralSchwartz Ξ σ C ζ) :
      ‖L f‖ ≤ (nu Ξ σ r f).toReal * M * ∫ q, B q ∂ν := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.const_mul _) (Filter.Eventually.of_forall (hbound f))
  have hpos : 0 ≤ ∫ q, B q ∂ν := by
    refine integral_nonneg fun q => mul_nonneg (sq_nonneg _) ?_
    exact Real.rpow_nonneg (add_nonneg zero_le_one (hσ _)) _
  have hc := continuous_of_nu_bound L r _ (mul_nonneg hM hpos) fun f => by
    rw [← mul_assoc]
    exact hest f
  refine ⟨⟨L, hc⟩, fun f => ⟨hint f, rfl, hest f, ?_⟩⟩
  intro μ μC _ hν F hF
  have ht := integral_on_lift ζ hν ha he F
  rw [hF] at ht
  exact ht

end Langlands.TraceFormula.Ordinary.WeightedCharacter
