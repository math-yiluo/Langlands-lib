import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGroupKernel

/-! # Uniform support under conjugation on compact elliptic sets in SL₂ -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F

/-- The smaller of the absolute values of the off-diagonal entries. -/
def offDiagonalMin (x : G) : ℝ := min ‖x.val 0 1‖ ‖x.val 1 0‖

theorem continuous_offDiagonalMin : Continuous (offDiagonalMin (F := F)) := by
  unfold offDiagonalMin
  fun_prop

theorem offDiagonalMin_pos {x : G} (hx : x ∈ ellipticSet F) : 0 < offDiagonalMin x := by
  have hn : x.val 0 1 * x.val 1 0 ≠ 0 := by
    intro h
    have hd := x.property
    rw [det_fin_two, h, sub_zero] at hd
    apply hx (x.val 0 0)
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
    linear_combination -hd
  exact lt_min (norm_pos_iff.mpr (left_ne_zero_of_mul hn))
    (norm_pos_iff.mpr (right_ne_zero_of_mul hn))

theorem conjugate_mem_ellipticSet {x : G} (hx : x ∈ ellipticSet F) (y : G) :
    y⁻¹ * x * y ∈ ellipticSet F := by
  have he : Matrix.trace (y⁻¹ * x * y).val = Matrix.trace x.val := by
    change Matrix.trace ((y⁻¹).val * x.val * y.val) = _
    rw [Matrix.trace_mul_cycle]
    change Matrix.trace (y * y⁻¹ * x).val = _
    rw [mul_inv_cancel, one_mul]
  intro c
  rw [he]
  exact hx c

variable [IsUltrametricDist F]

omit [IsUltrametricDist F] in
theorem offDiagonalMin_mul_sq_le_diagonal (x : G) (t : diagonal F) :
    offDiagonalMin x * (cartanRadius t.val) ^ 2 ≤ cartanRadius (t.val⁻¹ * x * t.val) := by
  have h := (cartanRadius_le_iff (t.val⁻¹ * x * t.val) _).mp le_rfl
  have h₀ := h 1 0
  have h₁ := h 0 1
  have he₀ : (t.val⁻¹ * x * t.val).val 1 0 = x.val 1 0 * t.val.val 0 0 ^ 2 := by
    change (adjugate t.val.val * x.val * t.val.val) 1 0 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [adjugate_fin_two, t.property.1, t.property.2]
    ring
  have he₁ : (t.val⁻¹ * x * t.val).val 0 1 = x.val 0 1 * t.val.val 1 1 ^ 2 := by
    change (adjugate t.val.val * x.val * t.val.val) 0 1 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [adjugate_fin_two, t.property.1, t.property.2]
    ring
  rw [he₀, norm_mul, norm_pow] at h₀
  rw [he₁, norm_mul, norm_pow] at h₁
  have he : cartanRadius t.val = max ‖t.val.val 0 0‖ ‖t.val.val 1 1‖ := by
    simp [cartanRadius, rowNorm, t.property.1, t.property.2]
  rw [he]
  rcases max_choice ‖t.val.val 0 0‖ ‖t.val.val 1 1‖ with h' | h' <;> rw [h']
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h₀
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h₁

/-- The two integral factors in Cartan decomposition preserve the matrix radius. -/
theorem exists_offDiagonalMin_bound (x y : G) :
    ∃ k ∈ integral F, offDiagonalMin (k⁻¹ * x * k) * cartanRadius y ^ 2 ≤
      cartanRadius (y⁻¹ * x * y) := by
  obtain ⟨k, hk, l, hl, t, rfl⟩ := cartan y
  refine ⟨k, hk, ?_⟩
  rw [cartanRadius_mul_right _ hl, cartanRadius_mul_left _ hk,
    show (k * t.val * l)⁻¹ * x * (k * t.val * l) =
      l⁻¹ * (t.val⁻¹ * (k⁻¹ * x * k) * t.val) * l by group,
    cartanRadius_mul_right _ hl, cartanRadius_mul_left _ ((integral F).inv_mem hl)]
  exact offDiagonalMin_mul_sq_le_diagonal _ t

variable [LocallyCompactSpace F]

/-- A uniform quadratic lower bound on any compact elliptic set. -/
theorem exists_elliptic_lower_bound {K : Set G} (hK : IsCompact K) (he : K ⊆ ellipticSet F) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ y : G, c * cartanRadius y ^ 2 ≤ cartanRadius (y⁻¹ * x * y) := by
  have hc : Continuous (fun z : G × G => offDiagonalMin (z.2⁻¹ * z.1 * z.2)) :=
    continuous_offDiagonalMin.comp (show Continuous (fun z : G × G => z.2⁻¹ * z.1 * z.2) by fun_prop)
  obtain ⟨c, hc', h⟩ := (hK.prod isCompact_integral).exists_forall_le' hc.continuousOn
    (fun z hz => offDiagonalMin_pos (conjugate_mem_ellipticSet (he hz.1) z.2))
  refine ⟨c, hc', fun x hx y => ?_⟩
  obtain ⟨k, hk, hxy⟩ := exists_offDiagonalMin_bound x y
  exact (mul_le_mul_of_nonneg_right (h (x,k) ⟨hx,hk⟩) (sq_nonneg _)).trans hxy

/-- Conjugations from a compact elliptic set into a compact target have a common cutoff. -/
theorem exists_cutoff_of_compact_elliptic {K L : Set G} (hK : IsCompact K)
    (he : K ⊆ ellipticSet F) (hL : IsCompact L) :
    ∃ T : ℝ, ∀ x ∈ K, ∀ y : G, y⁻¹ * x * y ∈ L → y ∈ (truncationData F).truncationSet T := by
  obtain ⟨c, hc, h⟩ := exists_elliptic_lower_bound hK he
  obtain ⟨R, hR⟩ := hL.bddAbove_image continuous_cartanRadius.continuousOn
  refine ⟨R / c, fun x hx y hy => ?_⟩
  rw [mem_truncationSet_iff_radius]
  have hb : cartanRadius y ^ 2 ≤ R / c := (le_div_iff₀ hc).mpr (by
    rw [mul_comm]; exact (h x hx y).trans (hR (Set.mem_image_of_mem _ hy)))
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith [le_abs_self (R / c), sq_nonneg (cartanRadius y - 1)]

theorem isCompact_preimage_elliptic {x : G} (hx : x ∈ ellipticSet F)
    {L : Set G} (hL : IsCompact L) : IsCompact ((fun y : G => y⁻¹ * x * y) ⁻¹' L) := by
  obtain ⟨T, hT⟩ := exists_cutoff_of_compact_elliptic isCompact_singleton
    (Set.singleton_subset_iff.mpr hx) hL
  exact (isCompact_truncationSet T).of_isClosed_subset (hL.isClosed.preimage (by fun_prop))
    (fun y hy => hT x rfl y hy)

/-- If the first test has elliptic support, the full two-variable integrand has compact
support, even without truncation. -/
theorem hasCompactSupport_ellipticDensity {f₁ f₂ : G → ℂ} (hk₁ : HasCompactSupport f₁)
    (hk₂ : HasCompactSupport f₂) (he : tsupport f₁ ⊆ ellipticSet F) :
    HasCompactSupport (ellipticDensity f₁ f₂) := by
  obtain ⟨T, hT⟩ := exists_cutoff_of_compact_elliptic hk₁.isCompact he hk₂.isCompact
  refine HasCompactSupport.of_support_subset_isCompact (hk₁.isCompact.prod (isCompact_truncationSet T)) ?_
  intro z hz
  have h := mul_ne_zero_iff.mp (show f₁ z.1 * conj (f₂ (z.2⁻¹ * z.1 * z.2)) ≠ 0 from hz)
  have hx := subset_tsupport f₁ h.1
  exact ⟨hx, hT _ hx _ (subset_tsupport f₂ (fun e => h.2 (by rw [e, map_zero])))⟩

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [IsFiniteMeasureOnCompacts dg]

/-- Absolute convergence in the conjugating element at every elliptic argument. -/
theorem integrable_elliptic_orbit {f : G → ℂ} (hf : Continuous f) (hk : HasCompactSupport f)
    (x : G) (hx : x ∈ ellipticSet F) : Integrable (fun y => conj (f (y⁻¹ * x * y))) dg := by
  have hc : Continuous (fun y : G => conj (f (y⁻¹ * x * y))) := by fun_prop
  apply hc.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_preimage_elliptic hx hk.isCompact) ?_
  intro y hy
  exact subset_tsupport _ (show f (y⁻¹ * x * y) ≠ 0 from fun h => hy (by simp [h]))

/-- Absolute convergence of the elliptic product integral when the first test has
elliptic support. -/
theorem integrable_ellipticDensity_of_support {f₁ f₂ : G → ℂ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (hk₁ : HasCompactSupport f₁) (hk₂ : HasCompactSupport f₂)
    (he : tsupport f₁ ⊆ ellipticSet F) : Integrable (ellipticDensity f₁ f₂) (dg.prod dg) := by
  have := secondCountable_group (F := F)
  have hc : Continuous (ellipticDensity f₁ f₂) := by unfold ellipticDensity; fun_prop
  exact hc.integrable_of_hasCompactSupport (hasCompactSupport_ellipticDensity hk₁ hk₂ he)

theorem integrableOn_elliptic_of_support [SigmaFinite dg] {f₁ f₂ : G → ℂ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (hk₁ : HasCompactSupport f₁) (hk₂ : HasCompactSupport f₂)
    (he : tsupport f₁ ⊆ ellipticSet F) :
    IntegrableOn (fun x => f₁ x * ∫ y, conj (f₂ (y⁻¹ * x * y)) ∂dg) (ellipticSet F) dg := by
  have hi := (integrable_ellipticDensity_of_support dg h₁ h₂ hk₁ hk₂ he).integral_prod_left
  simp only [ellipticDensity, integral_const_mul] at hi
  exact hi.integrableOn

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
