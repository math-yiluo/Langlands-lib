import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralQuotientHeight
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralProjectionSquareIntegrable

/-! # Minimal height on a central coset and the damped square on the quotient -/

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ENNReal Pointwise

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open HarishChandraSchwartz (CompactOpenSubgroup continuous_out_of_invariant lintegral_lintegral_out_eq)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {C : Subgroup G} {σ : G → ℝ}

private theorem height_attained (hC : IsClosed (C : Set G)) (hσ : Continuous σ)
    (hc : ∀ N : ℝ, IsCompact {g | σ g ≤ N}) (g : G) :
    ∃ z : C, σ (z.val * g) = centralInfHeight C σ g := by
  let f : C → ℝ := fun z => σ (z.val * g)
  have hf : Continuous f := hσ.comp (continuous_subtype_val.mul_const g)
  have hD : IsCompact {z : C | f z ≤ f 1} :=
    hC.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((Homeomorph.mulRight g).isClosedEmbedding.isCompact_preimage (hc (f 1)))
  obtain ⟨z, hz, hmin⟩ := hD.exists_isMinOn ⟨1, show f 1 ≤ f 1 from le_rfl⟩ hf.continuousOn
  refine ⟨z, Eq.symm (ciInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ (fun _ hw => ⟨z, hw⟩))⟩
  intro w
  rcases le_total (f w) (f 1) with hw | hw
  · exact hmin hw
  · exact le_trans (show f z ≤ f 1 from hz) hw

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem height_invariant (z : C) (g : G) :
    centralInfHeight C σ (z.val * g) = centralInfHeight C σ g := by
  unfold centralInfHeight
  simp only [← mul_assoc]
  exact (Equiv.mulRight z).iInf_comp (g := fun w : C => σ (w.val * g))

omit [IsTopologicalGroup G] in
private theorem height_level (hcenter : C ≤ Subgroup.center G) {K : CompactOpenSubgroup G}
    (hK : ∀ k ∈ K.toSubgroup, ∀ l ∈ K.toSubgroup, ∀ g, σ (k * g * l) = σ g)
    (k : G) (hk : k ∈ K.toSubgroup) (l : G) (hl : l ∈ K.toSubgroup) (g : G) :
    centralInfHeight C σ (k * g * l) = centralInfHeight C σ g := by
  apply iInf_congr
  intro z
  rw [← mul_assoc, ← mul_assoc, ← Subgroup.mem_center_iff.mp (hcenter z.property) k,
    mul_assoc k, hK k hk l hl]

private theorem height_continuous {K : CompactOpenSubgroup G} {τ : G → ℝ}
    (hK : ∀ k ∈ K.toSubgroup, ∀ l ∈ K.toSubgroup, ∀ g, τ (k * g * l) = τ g) :
    Continuous τ := by
  suffices IsLocallyConstant τ from this.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ho : IsOpen {y : G | x⁻¹ * y ∈ (K.1 : Set G)} :=
    K.1.isOpen.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ {y : G | x⁻¹ * y ∈ (K.1 : Set G)} := by
    simp only [Set.mem_ofPred_eq, inv_mul_cancel]
    exact K.1.one_mem
  filter_upwards [ho.mem_nhds hx] with y hy
  simpa only [one_mul, mul_inv_cancel_left] using hK 1 K.toSubgroup.one_mem (x⁻¹ * y) hy x

private theorem height_fiber_lower [MeasurableSpace G] [BorelSpace G]
    (μC : Measure C) [IsMulRightInvariant μC] (K : CompactOpenSubgroup G)
    (hK : ∀ k ∈ K.toSubgroup, ∀ l ∈ K.toSubgroup, ∀ g, σ (k * g * l) = σ g)
    {Ξ : G → ℝ} (hinv : ∀ (z : C) g, Ξ (z.val * g) = Ξ g) (s : ℝ) (g : G)
    (z : C) (hz : σ (z.val * g) = centralInfHeight C σ g) :
    ENNReal.ofReal (Ξ g ^ 2 * (1 + centralInfHeight C σ g) ^ (-s)) *
        μC {x : C | x.val ∈ K.toSubgroup} ≤
      ∫⁻ x : C, ENNReal.ofReal (Ξ (x.val * g) ^ 2 * (1 + σ (x.val * g)) ^ (-s)) ∂μC := by
  let S := {x : C | x.val ∈ K.toSubgroup}
  have ho : IsOpen S := K.1.isOpen.preimage continuous_subtype_val
  let f (x : C) := ENNReal.ofReal (Ξ (x.val * g) ^ 2 * (1 + σ (x.val * g)) ^ (-s))
  change _ ≤ ∫⁻ x, f x ∂μC
  rw [← lintegral_mul_right_eq_self (μ := μC) f z, ← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral S _)
  apply setLIntegral_mono' ho.measurableSet
  intro x hx
  have h := hK x.val hx 1 K.toSubgroup.one_mem (z.val * g)
  rw [mul_one, hz] at h
  unfold f
  rw [hinv, Subgroup.coe_mul, mul_assoc, h]

/-- The minimal height on central cosets is attained, continuous, invariant and proper modulo
the subgroup, and the damped square of a central-invariant weight descends to an integrable
function on the quotient with the same exponent. -/
theorem centralQuotientHeight : CentralQuotientHeightStatement.{u} := by
  intro G _ _ _ _ _ _ _ _ C hcenter hC σ K hσ₀ hσ hc hK τ
  have hmin := height_attained hC hσ hc
  have hτ₀ : ∀ g, 0 ≤ τ g := fun _ => le_ciInf fun _ => hσ₀ _
  have hlevel := height_level hcenter (K := K) hK
  have hτ : Continuous τ := height_continuous (K := K) hlevel
  refine ⟨hmin, hτ₀, hτ, height_invariant, hlevel, ?_, ?_⟩
  · intro N g hg
    obtain ⟨z, hz⟩ := hmin g
    exact ⟨z.val⁻¹, C.inv_mem z.property, z.val * g, hz.le.trans hg, inv_mul_cancel_left _ _⟩
  intro μ _ μC _ _ _ _ ν hν Ξ hΞ hinv s hfin
  have := hC.locallyCompactSpace
  have : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set G)
  let B (q : LeftQuotient C) := Ξ q.out ^ 2 * (1 + τ q.out) ^ (-s)
  have hB : Continuous B := by
    apply continuous_out_of_invariant (P := fun g => Ξ g ^ 2 * (1 + τ g) ^ (-s))
    · exact (hΞ.pow 2).mul (((continuous_const (y := (1 : ℝ))).add hτ).rpow_const
        (fun g => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (hτ₀ g)))))
    · intro z g
      simp only [hinv, τ, height_invariant]
  have hB₀ : ∀ q, 0 ≤ B q := fun q => by
    unfold B
    have := hτ₀ q.out
    positivity
  refine ⟨hB.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall hB₀)).mpr ?_⟩
  let S := {x : C | x.val ∈ K.toSubgroup}
  have ho : IsOpen S := K.1.isOpen.preimage continuous_subtype_val
  have hpos : 0 < μC S := ho.measure_pos μC ⟨1, K.toSubgroup.one_mem⟩
  let F (g : G) := ENNReal.ofReal (Ξ g ^ 2 * (1 + σ g) ^ (-s))
  have hF : Measurable F :=
    ((hΞ.pow 2).mul (((continuous_const (y := (1 : ℝ))).add hσ).rpow_const
      (fun g => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (hσ₀ g)))))).measurable.ennreal_ofReal
  have hprod : (∫⁻ q, ENNReal.ofReal (B q) ∂ν) * μC S < ⊤ := by
    rw [← lintegral_mul_const _ hB.measurable.ennreal_ofReal]
    change (∫⁻ g, F g ∂μ) < ⊤ at hfin
    rw [← lintegral_lintegral_out_eq hC hν hF] at hfin
    refine lt_of_le_of_lt (lintegral_mono fun q => ?_) hfin
    obtain ⟨z, hz⟩ := hmin q.out
    exact height_fiber_lower μC K hK hinv s q.out z hz
  rcases ENNReal.mul_lt_top_iff.mp hprod with h | h | h
  · exact h.1
  · exact h.trans_lt ENNReal.zero_lt_top
  · exact (hpos.ne' h).elim

end Langlands.TraceFormula.Ordinary.WeightedCharacter
