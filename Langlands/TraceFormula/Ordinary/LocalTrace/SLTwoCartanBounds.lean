import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoAsymptotic
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoRegularSupport
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoEllipticSupport

/-! # Reduction of orbital convergence to two estimates on Cartan balls -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate Filter
open scoped ENNReal Topology

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

section Domination

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "uT" => TruncationData.truncation (truncationData F)
local notation "v" ℓ => orbitalWeight (volumeWeight F (ENNReal.ofReal (ℓ : ℝ)⁻¹ • volume))

/-- One nonnegative split majorant for the unweighted and volume-weighted terms. -/
def splitBallDensity (ℓ T : ℝ) (z : diagonal F × Q × Q) : ℂ :=
  splitDensity (uT T) (uT T) z * ((1 + (v ℓ) z.2 : ℝ) : ℂ)

theorem cartanBall_test (T : ℝ) : IsLocallyConstant (uT T) ∧ HasCompactSupport (uT T) ∧
    IsEquivariant (Subgroup.center G) 1 (uT T) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ (truncationData F).truncationSet T
    · filter_upwards [(isClopen_truncationSet T).isOpen.eventually_mem hx] with y hy
      simp [TruncationData.truncation_apply, hx, hy]
    · filter_upwards [(isClopen_truncationSet T).isClosed.isOpen_compl.eventually_mem hx] with y hy
      simp [TruncationData.truncation_apply, hx,
        (show y ∉ (truncationData F).truncationSet T from hy)]
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_truncationSet T) ?_
    intro x hx
    by_contra hn
    exact hx (by simp [TruncationData.truncation_apply, hn])
  · intro z y
    simp [truncation_center]

omit [LocallyCompactSpace F] in
private theorem exists_cartanBall_bound {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (hk₁ : HasCompactSupport f₁) (h₂ : Continuous f₂) (hk₂ : HasCompactSupport f₂) :
    ∃ T C : ℝ, ∀ x y : G, ‖f₁ x * conj (f₂ y)‖ ≤ C * ‖uT T x * conj (uT T y)‖ := by
  obtain ⟨T, hT⟩ := (eventually_subset_truncationSet (hk₁.isCompact.union hk₂.isCompact)).exists
  have hc : Continuous (fun z : G × G => ‖f₁ z.1 * conj (f₂ z.2)‖) := by fun_prop
  obtain ⟨C, hC⟩ := (hk₁.isCompact.prod hk₂.isCompact).bddAbove_image hc.continuousOn
  refine ⟨T, max C 0, fun x y => ?_⟩
  by_cases h : f₁ x * conj (f₂ y) = 0
  · rw [h, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hx := subset_tsupport f₁ (left_ne_zero_of_mul h)
  have hy := subset_tsupport f₂ (show f₂ y ≠ 0 from fun e => h (by rw [e, map_zero, mul_zero]))
  have hb := hC (Set.mem_image_of_mem _ (show (x,y) ∈ tsupport f₁ ×ˢ tsupport f₂ from ⟨hx,hy⟩))
  simp only [TruncationData.truncation_apply, ite_eq_left (hT (Or.inl hx)),
    ite_eq_left (hT (Or.inr hy)), map_one, norm_one, mul_one]
  exact hb.trans (le_max_left _ _)

private theorem integrable_of_weight_majorant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hg : Integrable (fun x => g x * ((1 + w x : ℝ) : ℂ)) μ)
    (hf : Measurable f) (hfw : Measurable (fun x => f x * (w x : ℂ)))
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    Integrable f μ ∧ Integrable (fun x => f x * (w x : ℂ)) μ := by
  have h (x : X) : ‖f x‖ + ‖f x * (w x : ℂ)‖ ≤ C * ‖g x * ((1 + w x : ℝ) : ℂ)‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x),
      abs_of_nonneg (add_nonneg zero_le_one (hw x))]
    simpa only [mul_add, mul_one, mul_assoc] using
      mul_le_mul_of_nonneg_right (hb x) (add_nonneg zero_le_one (hw x))
  have hi := hg.norm.const_mul C
  exact ⟨hi.mono' hf.aestronglyMeasurable (ae_of_all _ fun x =>
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) (h x)),
    hi.mono' hfw.aestronglyMeasurable (ae_of_all _ fun x =>
      le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h x))⟩

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) (dt : Measure (diagonal F))
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

/-- Two absolute integrals with both tests equal to the same Cartan cutoff. -/
def CartanBounds (ℓ : ℝ) : Prop :=
  ∀ T : ℝ, Integrable (ellipticDensity (uT T) (uT T)) ((dg.restrict (ellipticSet F)).prod dg) ∧
    Integrable (splitBallDensity ℓ T) (dt.prod (dq.prod dq))

/-- Domination by a single Cartan cutoff works for any pair of continuous compact tests. -/
theorem integrable_densities_of_cartanBounds {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hb : CartanBounds dg dt dq ℓ) {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (hk₁ : HasCompactSupport f₁) (h₂ : Continuous f₂) (hk₂ : HasCompactSupport f₂) :
    Integrable (ellipticDensity f₁ f₂) ((dg.restrict (ellipticSet F)).prod dg) ∧
    Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)) ∧
    Integrable (fun z => splitDensity f₁ f₂ z * ((v ℓ) z.2 : ℂ)) (dt.prod (dq.prod dq)) := by
  have := secondCountable_group (F := F)
  obtain ⟨T, C, hC⟩ := exists_cartanBall_bound h₁ hk₁ h₂ hk₂
  obtain ⟨he, hs⟩ := hb T
  constructor
  · have hc : Continuous (ellipticDensity f₁ f₂) := by unfold ellipticDensity; fun_prop
    exact (he.norm.const_mul C).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z => hC z.1 (z.2⁻¹ * z.1 * z.2))
  · apply integrable_of_weight_majorant (C := C) (g := splitDensity (uT T) (uT T))
      (fun _ => ENNReal.toReal_nonneg) hs (measurable_splitDensity h₁ h₂)
      (measurable_splitDensity_mul h₁ h₂ hℓ)
    intro z
    simp only [splitDensity, norm_mul (normalizedAbs F _ : ℂ)]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)

end Domination

/-- The two Cartan estimates for the fixed slice model and normalized diagonal measure. -/
def CartanBoundsFamily : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [CharZero F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
    [BorelSpace (SpecialLinearGroup (Fin 2) F)]
    (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
    (dt : Measure (diagonal F)) [dt.IsHaarMeasure] {ℓ : ℝ},
    dt {t | ‖t.val.val 0 0‖ = 1} = 1 → 0 < ℓ → lattice F = AddSubgroup.zmultiples ℓ →
    CartanBounds dg dt (sliceMeasure dg (diagonal F) (heightSlice F)) ℓ

theorem cartanBounds_of_convergence (hc : SLTwoConvergenceStatement.{u}) :
    CartanBoundsFamily.{u} := by
  intro F _ _ _ _ _ _ dg _ dt _ ℓ ht hℓ hΛ T
  obtain ⟨hl, hk, he⟩ := cartanBall_test (F := F) T
  obtain ⟨_, h, hf, hv⟩ := integrable_densities_of_convergence dg dt _ hc ht
    (isWeilQuotient_sliceMeasure dg dt ht) hℓ hΛ hl hk he hl hk he
  refine ⟨h, ?_⟩
  unfold splitBallDensity
  simpa only [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one,
    Pi.add_def] using hf.add hv

/-- Once the constant term is unique, convergence reduces to the two positive estimates. -/
theorem convergence_of_cartanBounds (hu : UniqueConstantTermStatement.{0,0})
    (hb : CartanBoundsFamily.{u}) : SLTwoConvergenceStatement.{u} := by
  intro F _ _ _ _ _ _ dg _ dt _ dq ζ f₁ f₂ ℓ ht hw hℓ hΛ hl₁ hk₁ he₁ hl₂ hk₂ he₂
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  have hσ := sigmaFinite_of_weil dg dt dq ht hw
  have hball : CartanBounds dg dt dq ℓ := by
    rw [eq_sliceMeasure dg dt dq ht hw]
    exact hb dg dt ht hℓ hΛ
  obtain ⟨he, hf, hv⟩ := integrable_densities_of_cartanBounds dg dt dq hℓ hball
    hl₁.continuous hk₁ hl₂.continuous hk₂
  refine ⟨hσ, (integrable_kernel_and_diagonal dg hl₁.continuous hl₂.continuous hk₁ he₁ he₂).2,
    integrable_regular_split dg dt dq ht hw hℓ hΛ hl₁.continuous hk₁ hl₂.continuous hk₂, ?_,
    (integral_splitDensity_sub dt dq hℓ hΛ (uniqueConstantTerm_lattice hu hℓ hΛ) f₁ f₂ hf hv).1,
    ?_, integrable_elliptic_orbit dg hl₂.continuous hk₂, ?_⟩
  · apply hf.integral_prod_left.congr
    filter_upwards [hf.prod_right_ae] with γ hγ
    rw [integral_prod _ hγ]
    simp only [splitDensity, orbitalDensity, integral_const_mul, orbitalProduct]
  · apply hv.integral_prod_left.congr
    filter_upwards [hv.prod_right_ae] with γ hγ
    rw [integral_prod _ hγ]
    simp only [splitDensity, orbitalDensity, orbitalWeight, mul_assoc, integral_const_mul,
      volumeOrbital]
  · apply he.integral_prod_left.congr
    filter_upwards with x
    simp only [ellipticDensity, integral_const_mul]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
