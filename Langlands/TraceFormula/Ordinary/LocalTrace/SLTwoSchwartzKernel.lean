import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSchwartzDensity

/-! # Absolute convergence of the central kernel on Cartan Schwartz pairs -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "S" => π.GroupSchwartz ζ × π.GroupSchwartz ζ
local notation "p" => (π.val : F)

private theorem marginal_bound (n m : ℕ) (h : haarScale (p^n)⁻¹ ≤ haarScale (p^m)⁻¹) :
    dg (π.cartanBall n) ≤ 2 * dg (integral F) * ((n+m+1 : ℕ) : ℝ≥0∞) *
      haarScale (p^n)⁻¹ * haarScale (p^m)⁻¹ := by
  apply (π.measure_cartanBall_le dg n).trans
  have hnm : 2 * (n : ℝ≥0∞) + 1 ≤ 2 * ((n+m+1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 * n + 1 ≤ 2 * (n+m+1) by omega)
  change (2 * (n : ℝ≥0∞) + 1) * (dg (integral F) * haarScale (((p^n)⁻¹)^2)) ≤ _
  rw [sq, haarScale_mul]
  apply (mul_le_mul' hnm (mul_le_mul_right (mul_le_mul_right h _) _)).trans
  exact le_of_eq (by ac_rfl)

section Marginal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {x y : X → SpecialLinearGroup (Fin 2) F}

/-- Marginal bounds suffice for pairs of translates, including conjugation
by an element ranging over a set of finite measure. -/
theorem integrable_radial_of_marginals (hx : Measurable x) (hy : Measurable y)
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hu : ∀ n, μ (x ⁻¹' π.cartanBall n) ≤ A * dg (π.cartanBall n))
    (hv : ∀ n, μ (y ⁻¹' π.cartanBall n) ≤ A * dg (π.cartanBall n)) :
    Integrable (fun z => π.radialDecay 3 (x z) * π.radialDecay 3 (y z)) μ := by
  refine π.integrable_radialDecay hx hy 1 ⟨A * (2 * dg (integral F)), ?_, ?_⟩
  · exact ENNReal.mul_ne_top hA (ENNReal.mul_ne_top (by norm_num)
      (isCompact_integral.measure_lt_top.ne))
  intro n m
  rw [pow_one]
  rcases le_total (haarScale (p^n)⁻¹) (haarScale (p^m)⁻¹) with h|h
  · refine le_trans (b := μ (x ⁻¹' π.cartanBall n)) (measure_mono fun _ hz => hz.1) ?_
    apply ((hu n).trans (mul_le_mul_right (π.marginal_bound dg n m h) A)).trans
    exact le_of_eq (by ac_rfl)
  · refine le_trans (b := μ (y ⁻¹' π.cartanBall m)) (measure_mono fun _ hz => hz.2) ?_
    apply ((hv m).trans (mul_le_mul_right (π.marginal_bound dg m n h) A)).trans
    exact le_of_eq (by rw [Nat.add_comm m n]; ac_rfl)

theorem continuousDensity_of_marginals (hx : Measurable x) (hy : Measurable y)
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hu : ∀ n, μ (x ⁻¹' π.cartanBall n) ≤ A * dg (π.cartanBall n))
    (hv : ∀ n, μ (y ⁻¹' π.cartanBall n) ≤ A * dg (π.cartanBall n)) :
    ContinuousDensity μ (fun (f : S) z => f.1 (x z) * conj (f.2 (y z))) := by
  refine ContinuousDensity.of_majorant (π.integrable_radial_of_marginals dg hx hy hA hu hv)
    ?_ ?_ (π.pairBound 3) (fun f => (π.continuous_pairBound 3 f).continuousAt)
    (π.pairBound_self 3) (fun f g => ae_of_all _ fun z => π.norm_tensor_sub_le 3 f g _ _)
  · intro f
    have h₁ := (π.continuous_groupSchwartz f.1).measurable
    have h₂ := (π.continuous_groupSchwartz f.2).measurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  · funext z
    exact zero_mul _

end Marginal

theorem continuousDensity_translates (x y : G) :
    ContinuousDensity dg (fun (f : S) u => f.1 (x * u) * conj (f.2 (u * y))) := by
  have := rightInvariant_group dg
  refine π.continuousDensity_of_marginals (μ := dg) (ζ := ζ) dg
    (measurable_const_mul x) (measurable_mul_const y)
    (A := 1) (by simp) ?_ ?_
  · intro n
    rw [measure_preimage_mul, one_mul]
  · intro n
    rw [measure_preimage_mul_right, one_mul]

theorem memLp_two (f : π.GroupSchwartz ζ) : MemLp (f : G → ℂ) 2 dg := by
  rw [memLp_two_iff_integrable_sq_norm (π.continuous_groupSchwartz f).aestronglyMeasurable]
  have h := ((π.continuousDensity_translates dg 1 1).integrable (f,f)).norm
  simpa only [one_mul, mul_one, norm_mul, Complex.norm_conj, sq] using h

/-- The finite measure in the conjugating variable need not be Haar. -/
theorem continuousDensity_conjugation (ν : Measure G) [IsFiniteMeasure ν] :
    ContinuousDensity (dg.prod ν) (fun f : S => ellipticDensity f.1 f.2) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  have hc : Measurable (fun z : G × G => z.2⁻¹ * z.1 * z.2) := by fun_prop
  refine π.continuousDensity_of_marginals (μ := dg.prod ν) (ζ := ζ) dg measurable_fst hc
    (measure_ne_top ν Set.univ) ?_ ?_
  · intro n
    rw [Measure.prod_apply_symm ((π.isCompact_cartanBall n).measurableSet.preimage measurable_fst)]
    change (∫⁻ _ : G, dg (π.cartanBall n) ∂ν) ≤ _
    rw [lintegral_const, mul_comm]
  · intro n
    rw [Measure.prod_apply_symm ((π.isCompact_cartanBall n).measurableSet.preimage hc)]
    change (∫⁻ y : G, dg ((fun x => y⁻¹ * x) ⁻¹' ((fun x => x * y) ⁻¹' π.cartanBall n)) ∂ν) ≤ _
    simp only [measure_preimage_mul, measure_preimage_mul_right, lintegral_const, mul_comm, le_refl]

/-- Product Haar measure with the conjugating element confined to the Cartan cutoff. -/
def cutoffMeasure (T : ℝ) : Measure (G × G) :=
  dg.prod (dg.restrict ((SLTwo.truncationData F).truncationSet T))

local notation "ν" => dg.map (QuotientGroup.mk (s := Subgroup.center G))

omit [BorelSpace (SpecialLinearGroup (Fin 2) F)] in
theorem cutoffMeasure_eq (T : ℝ) :
    cutoffMeasure dg T = (dg.prod dg).restrict (Set.univ ×ˢ ((SLTwo.truncationData F).truncationSet T)) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  rw [← Measure.prod_restrict, Measure.restrict_univ, cutoffMeasure]

theorem continuousDensity_cutoff (T : ℝ) :
    ContinuousDensity (cutoffMeasure dg T) (fun f : S => ellipticDensity f.1 f.2) := by
  have : IsFiniteMeasure (dg.restrict ((SLTwo.truncationData F).truncationSet T)) :=
    isFiniteMeasure_restrict.mpr (isCompact_truncationSet T).measure_lt_top.ne
  exact π.continuousDensity_conjugation dg (dg.restrict ((SLTwo.truncationData F).truncationSet T))

omit [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  [LocallyCompactSpace F] in
private theorem cutoff_eq_indicator (a b : G → ℂ) (T : ℝ) :
    (fun z : G × G => ellipticDensity a b z * (SLTwo.truncationData F).truncation T z.2) =
      (Set.univ ×ˢ ((SLTwo.truncationData F).truncationSet T)).indicator (ellipticDensity a b) := by
  classical
  funext z
  simp [Set.indicator_apply, TruncationData.truncation_apply]

theorem integrable_groupDensity (f : S) (T : ℝ) : Integrable
    (fun z : G × G => ellipticDensity f.1 f.2 z * (SLTwo.truncationData F).truncation T z.2)
    (dg.prod dg) := by
  have hi := (π.continuousDensity_cutoff dg T).integrable f
  rw [cutoffMeasure_eq] at hi
  rw [cutoff_eq_indicator, integrable_indicator_iff (MeasurableSet.univ.prod
    (isCompact_truncationSet T).measurableSet)]
  exact hi

theorem integrable_kernel_and_diagonal (f : S) :
    (∀ x y : G, Integrable (onQuotient fun u => f.1 (x * u) * conj (f.2 (u * y))) ν) ∧
    ∀ T : ℝ, Integrable
      (onQuotient fun x => kernel ν f.1 f.2 x x * (SLTwo.truncationData F).truncation T x) ν := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have h₁ := (π.continuous_groupSchwartz f.1).measurable
  have h₂ := (π.continuous_groupSchwartz f.2).measurable
  have he₁ := CentralSchwartz.isEquivariant f.1
  have he₂ := CentralSchwartz.isEquivariant f.2
  constructor
  · intro x y
    rw [integrable_onQuotient_map_iff dg (by fun_prop)
      (isEquivariant_kernelIntegrand le_rfl he₁ he₂ x y)]
    exact (π.continuousDensity_translates dg x y).integrable f
  · intro T
    exact integrable_kernel_diagonal_map dg le_rfl h₁ h₂ he₁ he₂
      (continuous_truncation T).measurable (truncation_center T) (π.integrable_groupDensity dg f T)

theorem truncatedKernel_eq_integral (f : S) (T : ℝ) :
    truncatedKernel ν ν (SLTwo.truncationData F) f.1 f.2 T =
      ∫ z, ellipticDensity f.1 f.2 z ∂cutoffMeasure dg T := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  rw [truncatedKernel_map dg le_rfl (π.continuous_groupSchwartz f.1).measurable
    (π.continuous_groupSchwartz f.2).measurable (CentralSchwartz.isEquivariant f.1)
    (CentralSchwartz.isEquivariant f.2) _ _ (continuous_truncation T).measurable (truncation_center T)]
  refine (integral_prod_symm _ (π.integrable_groupDensity dg f T)).symm.trans ?_
  rw [cutoff_eq_indicator, integral_indicator (MeasurableSet.univ.prod
    (isCompact_truncationSet T).measurableSet), cutoffMeasure_eq]

theorem truncatedKernel_eq_groupTruncation (f : S) (T : ℝ) :
    truncatedKernel ν ν (SLTwo.truncationData F) f.1 f.2 T = groupTruncation dg f.1 f.2 T := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  rw [π.truncatedKernel_eq_integral, cutoffMeasure_eq, ← integral_indicator
    (MeasurableSet.univ.prod (isCompact_truncationSet T).measurableSet), ← cutoff_eq_indicator,
    integral_prod _ (π.integrable_groupDensity dg f T)]
  rfl

theorem continuous_truncatedKernel (T : ℝ) :
    Continuous (fun f : S => truncatedKernel ν ν (SLTwo.truncationData F) f.1 f.2 T) :=
  (π.continuousDensity_cutoff (ζ := ζ) dg T).continuous_integral.congr fun f =>
    (π.truncatedKernel_eq_integral dg f T).symm

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
