import Langlands.TraceFormula.Ordinary.OutsideCorrection

/-! # Face limits of products of normalized rank-one factors -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology ContDiff

namespace Langlands.TraceFormula.Ordinary.OutsideSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R T : Finset E} {a L : Submodule ℝ E} {f g : E → ℝ → ℂ}

/-- The directions in `T` are fixed. Each root contributes one of its two normalized
shift ratios according to the sign of the chamber. -/
def rootProduct (a : Submodule ℝ E) (T : Finset E) (f g : E → ℝ → ℂ) : Family a :=
  fun S Λ => ∏ α ∈ T, (if α ∈ S then f α else g α) (Λ (restrictedRoot a α))

/-- Only first derivatives at the origin enter the chamber limit. -/
def Normalized (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (f g : E → ℝ → ℂ) : Prop :=
  ∀ α ∈ T, α ∈ R ∧ restrictedRoot a α ≠ 0 ∧ DifferentiableAt ℝ (f α) 0 ∧ f α 0 = 1 ∧
    DifferentiableAt ℝ (g α) 0 ∧ g α 0 = 1

/-- Chamber polynomial for a subset of the root directions. -/
def wallProduct (a : Submodule ℝ E) (T : Finset E) : Family a :=
  fun S Λ => ∏ α ∈ T, if α ∈ S then 0 else (Λ (restrictedRoot a α) : ℂ)

theorem wallProduct_family (h : T ⊆ R) : IsFamily R a (wallProduct a T) := by
  constructor
  · intro S _
    refine contDiff_prod fun α _ => ?_
    by_cases hα : α ∈ S
    · simp only [hα, ite_true]
      exact contDiff_const
    · have he : ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => Λ (restrictedRoot a α)) :=
        contDiff_id.clm_apply contDiff_const
      simpa [hα, Function.comp_def] using Complex.ofRealCLM.contDiff.comp he
  · intro S _ S' _ v hv Λ hΛ
    refine Finset.prod_congr rfl fun α hα => ?_
    by_cases he : ∃ t : ℝ, restrictedRoot a α = t • v
    · obtain ⟨t, ht⟩ := he
      simp [ht, hΛ]
    · simp [hv.2.2 α (h hα) (not_exists.mp he)]

theorem wallProduct_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (h : T ⊆ R) :
    Tendsto (fun x : a => cM R a (wallProduct a T) (innerSL ℝ x)) (approach R a)
      (𝓝 (coefficient R a (wallProduct a T))) := by
  obtain ⟨z, hz⟩ := exists_face_limit hR ha (wallProduct_family h) (a.zero_mem)
  have he : posSet R (0 : E) = ∅ := by simp [posSet]
  simp only [he, cQM, leviRoots_empty, Finset.empty_union] at hz
  unfold coefficient
  change Tendsto (fun x : a => cM R a (wallProduct a T) (innerSL ℝ x)) (approach R a) (𝓝 z) at hz
  rw [hz.limUnder_eq]
  exact hz

/-- The polynomial in the differences of derivatives, with geometric coefficients
obtained from the chamber polynomials. -/
def derivativeSum (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (f g : E → ℝ → ℂ) : ℂ :=
  ∑ J ∈ T.powerset, (∏ α ∈ J, (deriv (g α) 0 - deriv (f α) 0)) *
    coefficient R a (wallProduct a J)

private def slopeDiff (f g : ℝ → ℂ) (t : ℝ) := (t : ℂ)⁻¹ * (g t - f t)

private theorem chamber_expansion (h : Normalized R a T f g) (S : Finset E)
    {Λ : StrongDual ℝ a} (hΛ : OffWalls R a Λ) :
    rootProduct a T f g S Λ = ∑ J ∈ T.powerset,
      ((∏ α ∈ J, slopeDiff (f α) (g α) (Λ (restrictedRoot a α))) *
       (∏ α ∈ T \ J, f α (Λ (restrictedRoot a α)))) * wallProduct a J S Λ := by
  let A (α : E) := slopeDiff (f α) (g α) (Λ (restrictedRoot a α)) *
    (if α ∈ S then 0 else (Λ (restrictedRoot a α) : ℂ))
  let B (α : E) := f α (Λ (restrictedRoot a α))
  have he : rootProduct a T f g S Λ = ∏ α ∈ T, (A α + B α) := by
    refine Finset.prod_congr rfl fun α hα => ?_
    obtain ⟨hm, hn, -⟩ := h α hα
    by_cases hs : α ∈ S
    · simp [A, B, hs]
    · have hn' := Complex.ofReal_ne_zero.mpr (hΛ α hm hn)
      simp only [A, B, slopeDiff, hs, ↓reduceIte]
      rw [mul_comm _ (Λ (restrictedRoot a α) : ℂ), ← mul_assoc, mul_inv_cancel₀ hn', one_mul,
        sub_add_cancel]
  rw [he, Finset.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [A, B, wallProduct, Finset.prod_mul_distrib]
  ring

private theorem cM_expansion (h : Normalized R a T f g)
    {Λ : StrongDual ℝ a} (hΛ : OffWalls R a Λ) :
    cM R a (rootProduct a T f g) Λ = ∑ J ∈ T.powerset,
      ((∏ α ∈ J, slopeDiff (f α) (g α) (Λ (restrictedRoot a α))) *
       (∏ α ∈ T \ J, f α (Λ (restrictedRoot a α)))) * cM R a (wallProduct a J) Λ := by
  simp only [cM, chamber_expansion h _ hΛ, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem tendsto_root_coordinate {α : E} (hm : α ∈ R) (hn : restrictedRoot a α ≠ 0) :
    Tendsto (fun x : a => innerSL ℝ x (restrictedRoot a α)) (approach R a) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun x : a => innerSL ℝ x (restrictedRoot a α)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx α hm hn

private theorem tendsto_slopeDiff {u v : ℝ → ℂ} (hu : DifferentiableAt ℝ u 0)
    (hu0 : u 0 = 1) (hv : DifferentiableAt ℝ v 0) (hv0 : v 0 = 1) :
    Tendsto (slopeDiff u v) (𝓝[≠] 0) (𝓝 (deriv v 0 - deriv u 0)) := by
  unfold slopeDiff
  simpa [Complex.real_smul, hu0, hv0] using
    (hv.hasDerivAt.sub hu.hasDerivAt).tendsto_slope_zero

/-- A first derivative formula for the full limit, with potentially unrelated
opposite roots. No higher derivatives of the factors are needed. -/
theorem rootProduct_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (h : Normalized R a T f g) :
    Tendsto (fun x : a => cM R a (rootProduct a T f g) (innerSL ℝ x)) (approach R a)
      (𝓝 (derivativeSum R a T f g)) := by
  have he : (fun x : a => cM R a (rootProduct a T f g) (innerSL ℝ x)) =ᶠ[approach R a]
      (fun x => ∑ J ∈ T.powerset,
        ((∏ α ∈ J, slopeDiff (f α) (g α) (innerSL ℝ x (restrictedRoot a α))) *
         (∏ α ∈ T \ J, f α (innerSL ℝ x (restrictedRoot a α)))) *
         cM R a (wallProduct a J) (innerSL ℝ x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact cM_expansion h hx
  apply Tendsto.congr' he.symm
  unfold derivativeSum
  refine tendsto_finsetSum _ fun J hJ => ?_
  have hs := Finset.mem_powerset.mp hJ
  apply Tendsto.mul _ (wallProduct_limit hR ha (show J ⊆ R from fun α hα => (h α (hs hα)).1))
  have ht : Tendsto (fun x : a => ∏ α ∈ T \ J, f α (innerSL ℝ x (restrictedRoot a α)))
      (approach R a) (𝓝 (∏ _α ∈ T \ J, (1 : ℂ))) := by
    refine tendsto_finsetProd _ fun α hα => ?_
    obtain ⟨hm, hn, hd, h0, -⟩ := h α (Finset.mem_sdiff.mp hα).1
    rw [← h0]
    exact hd.continuousAt.tendsto.comp ((tendsto_root_coordinate hm hn).mono_right
      nhdsWithin_le_nhds)
  rw [Finset.prod_const_one] at ht
  rw [← mul_one (∏ α ∈ J, (deriv (g α) 0 - deriv (f α) 0))]
  refine Tendsto.mul ?_ ht
  refine tendsto_finsetProd _ fun α hα => ?_
  obtain ⟨hm, hn, hd, h0, hd', h0'⟩ := h α (hs hα)
  exact (tendsto_slopeDiff hd h0 hd' h0').comp (tendsto_root_coordinate hm hn)

theorem coefficient_rootProduct (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (h : Normalized R a T f g) :
    coefficient R a (rootProduct a T f g) = derivativeSum R a T f g :=
  (rootProduct_limit hR ha h).limUnder_eq

/-- Roots belonging to the Levi of split space `L`. -/
def subsystem (R : Finset E) (L : Submodule ℝ E) :=
  R.filter fun α => restrictedRoot L α = 0

theorem subsystem_eq (hR : IsRootSet R) {y : E} (hy : IsRegular R L y) :
    subsystem R L = leviRoots R (posSet R y) := by
  ext α
  rw [subsystem, Finset.mem_filter, mem_leviRoots_posSet_iff hR]
  refine and_congr_right fun hα => ⟨fun he =>
    (restrictedRoot_eq_zero_iff_forall_inner L α).mp he _ hy.1, fun he => ?_⟩
  exact not_ne_iff.mp (fun hn => hy.2 α hα hn he)

theorem subsystem_centralSpace (R : Finset E) : subsystem R (centralSpace R) = R := by
  apply Finset.filter_true_of_mem
  intro α hα
  exact (restrictedRoot_eq_zero_iff_forall_inner _ _).mpr fun _ hx =>
    mem_centralSpace_iff.mp hx α hα

theorem Normalized.inter (h : Normalized R a T f g) (S : Finset E) :
    Normalized S a (T ∩ S) f g := by
  intro α hα
  obtain ⟨hm, hs⟩ := Finset.mem_inter.mp hα
  exact ⟨hs, (h α hm).2⟩

theorem approach_anti {S : Finset E} (hs : S ⊆ R) (a : Submodule ℝ E) :
    approach R a ≤ approach S a :=
  nhdsWithin_mono _ fun _ hx α hα => hx α (hs hα)

private theorem face_product (Q : Finset E) (Λ : StrongDual ℝ a) :
    cQM R a (rootProduct a T f g) Q Λ =
      cM (leviRoots R Q) a (rootProduct a (T ∩ leviRoots R Q) f g) Λ *
        rootProduct a (T \ leviRoots R Q) f g Q Λ := by
  rw [cQM, cM, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [mul_right_comm]
  apply congrArg (· * (theta a S Λ)⁻¹)
  unfold rootProduct
  rw [← Finset.prod_inter_mul_prod_sdiff T (leviRoots R Q)]
  congr 1
  · refine Finset.prod_congr rfl fun α hα => ?_
    have hn := (Finset.mem_filter.mp (Finset.mem_inter.mp hα).2).2.1
    simp [hn]
  · refine Finset.prod_congr rfl fun α hα => ?_
    have hs : S ⊆ leviRoots R Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hn : α ∉ S := fun h => (Finset.mem_sdiff.mp hα).2 (hs h)
    simp [hn]

theorem rootProduct_tendsto_one (h : Normalized R a T f g) (Q : Finset E) :
    Tendsto (fun x : a => rootProduct a T f g Q (innerSL ℝ x)) (approach R a) (𝓝 1) := by
  rw [← Finset.prod_const_one (s := T) (M := ℂ)]
  unfold rootProduct
  refine tendsto_finsetProd _ fun α hα => ?_
  obtain ⟨hm, hn, hu, hu0, hv, hv0⟩ := h α hα
  have ht := (tendsto_root_coordinate hm hn).mono_right nhdsWithin_le_nhds
  by_cases he : α ∈ Q
  · rw [← hu0]
    simp only [he, ite_true]
    exact hu.continuousAt.tendsto.comp ht
  · rw [← hv0]
    simp only [he, ↓reduceIte]
    exact hv.continuousAt.tendsto.comp ht

/-- The face values use only the active roots in the Levi and are independent
of the chamber above it. -/
def rootLimits (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (f g : E → ℝ → ℂ)
    (L : Submodule ℝ E) : ℂ :=
  derivativeSum (subsystem R L) a (T ∩ subsystem R L) f g

theorem rootProduct_limits (hR : IsRootSet R) (ha : IsLeviSpace R a) (h : Normalized R a T f g) :
    HasLimits R a (rootProduct a T f g) (rootLimits R a T f g) := by
  intro L hL y hy
  have hy' := ((mem_leviSpaces_iff hR ha L).mp hL).1 hy.1
  let S := leviRoots R (posSet R y)
  have h1 := (rootProduct_limit (isRootSet_leviRoots_posSet hR y)
    (isLeviSpace_leviRoots ha ⟨y, hy'⟩) (h.inter S)).mono_left
    (approach_anti (show S ⊆ R from Finset.filter_subset _ _) a)
  have hr : Normalized R a (T \ S) f g := fun α hα => h α (Finset.mem_sdiff.mp hα).1
  have ht := h1.mul (rootProduct_tendsto_one hr (posSet R y))
  rw [mul_one] at ht
  simp only [face_product, rootLimits, subsystem_eq hR hy]
  exact ht

theorem rootLimits_self (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (h : Normalized R a T f g) : rootLimits R a T f g a = 1 := by
  obtain ⟨y, hy⟩ := exists_regular_point R a
  have hp : posSet R y ∈ parabolics R a := mem_parabolics_iff.mpr ⟨y, hy, rfl⟩
  have ht := rootProduct_limits hR ha h a (self_mem_leviSpaces hR ha) y hy
  simp only [cQM_parabolic hR hp] at ht
  exact tendsto_nhds_unique ht (rootProduct_tendsto_one h (posSet R y))

theorem rootLimits_centralSpace (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (h : Normalized R a T f g) :
    rootLimits R a T f g (centralSpace R) = coefficient R a (rootProduct a T f g) := by
  rw [rootLimits, subsystem_centralSpace, Finset.inter_eq_left.mpr (show T ⊆ R from
    fun α hα => (h α hα).1), coefficient_rootProduct hR ha h]

end Langlands.TraceFormula.Ordinary.OutsideSplitting
