import Langlands.TraceFormula.Ordinary.OutsideChange

/-! # Reduction of the normalizing coefficient estimates to rank one -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical MeasureTheory
open scoped RealInnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary
open OutsideSplitting OutsideEstimate

section Transport
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

theorem OutsideEstimate.AnalyticEstimate.comp_equiv {f : G → ℂ} (hf : AnalyticEstimate f)
    (e : F ≃L[ℝ] G) : AnalyticEstimate (fun x => f (e x)) := by
  let μ : Measure F := Measure.addHaar
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨n, hn⟩ := hf.weighted (μ.map e)
  let C := 1 + ‖(e : F →L[ℝ] G)‖
  have hc : 1 ≤ C := le_add_of_nonneg_right (norm_nonneg _)
  have ha : AnalyticOnNhd ℝ (fun x => f (e x)) Set.univ :=
    hf.1.comp ((e : F →L[ℝ] G).analyticOnNhd _) (Set.mapsTo_univ _ _)
  refine ⟨ha, n, (((hn n le_rfl).comp_measurable e.continuous.measurable).const_mul
    (C ^ n)).mono' ?_ ?_⟩
  · exact (ha.continuous.measurable.norm.div
      ((measurable_const.add measurable_id.norm).pow_const _)).aestronglyMeasurable
  filter_upwards with x
  change ‖‖f (e x)‖ / (1 + ‖x‖) ^ n‖ ≤ C ^ n * (‖f (e x)‖ / (1 + ‖e x‖) ^ n)
  rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_le_div_iff₀ (by positivity)
    (by positivity), mul_comm (C ^ n), mul_assoc, ← mul_pow]
  have h : 1 + ‖e x‖ ≤ C * (1 + ‖x‖) := by
    rw [mul_add, mul_one]
    refine add_le_add hc (((e : F →L[ℝ] G).le_opNorm x).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h n) (norm_nonneg _)

end Transport

namespace OutsideRatios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R P T : Finset E} {a L : Submodule ℝ E} {α : E}

private theorem double_approach (R : Finset E) (a : Submodule ℝ E) :
    Tendsto (fun x : a => (2 : ℝ) • x) (approach R a) (approach R a) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous (fun x : a => (2 : ℝ) • x) := by fun_prop
    simpa using (h.tendsto 0).mono_left (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change OffWalls R a (innerSL ℝ x) at hx
    intro β hβ hne
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_ne_zero two_ne_zero (hx β hβ hne)

private theorem scale_wall (Λ : StrongDual ℝ a) (T S : Finset E) :
    wallProduct a T S ((2 : ℝ) • Λ) = (2 : ℂ) ^ T.card * wallProduct a T S Λ := by
  unfold wallProduct
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  by_cases h : β ∈ S <;> simp [h, smul_apply]

/-- The polynomial in the logarithmic derivatives is homogeneous in the
relative rank. Scale the regular directions by two in the defining limit. -/
theorem wall_degree (hR : IsRootSet R) (ha : IsLeviSpace R a) (hT : T ⊆ R)
    (h : T.card ≠ Module.finrank ℝ (relativeSpace R a)) :
    coefficient R a (wallProduct a T) = 0 := by
  let n := Module.finrank ℝ (relativeSpace R a)
  let z := coefficient R a (wallProduct a T)
  have ht := wallProduct_limit hR ha hT
  have he : z * (2 : ℂ) ^ n = z * (2 : ℂ) ^ T.card := by
    apply tendsto_nhds_unique ((ht.comp (double_approach R a)).mul_const ((2 : ℂ) ^ n))
    apply (ht.mul_const ((2 : ℂ) ^ T.card)).congr'
    filter_upwards with x
    simp only [Function.comp_apply, cM, map_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hs : theta a S ((2 : ℝ) • innerSL ℝ x) = (2 : ℂ) ^ n * theta a S (innerSL ℝ x) := by
      have hc : Fintype.card (simpleRoots a S) = n :=
        (Module.finrank_eq_card_basis (chamberBasis hR ha hS)).symm
      unfold theta thetaOf
      simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc]
      ring
    rw [scale_wall, hs, mul_inv_rev, mul_assoc _ (_ * _), mul_assoc _ _ ((2 : ℂ) ^ n),
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    ring
  by_contra hz
  have hp : (2 : ℝ) ^ T.card = (2 : ℝ) ^ n := by
    exact_mod_cast (mul_left_cancel₀ hz he).symm
  exact h ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hp)

/-- A polynomial in one scalar slope per root, evaluated in the root coordinates. -/
def polynomial (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (b : E → ℝ → ℂ) :
    Coefficients a := fun L x =>
  ∑ J ∈ (T ∩ subsystem R L).powerset, (∏ β ∈ J, b β (coord a x β)) *
    coefficient (subsystem R L) a (wallProduct a J)

variable {b : E → ℝ → ℂ}

section Single
variable [MeasurableSpace E] [BorelSpace E]

theorem estimate_coord (hle : L ≤ a) (hα : α ∈ subsystem R L) (hn : restrictedRoot a α ≠ 0)
    (hr : Module.finrank ℝ ↥(a ⊓ Lᗮ) = 1) {f : ℝ → ℂ} (hf : AnalyticEstimate f) :
    AnalyticEstimate (fun x : ↥(a ⊓ Lᗮ) => f (coord a x α)) := by
  let φ := (innerSL ℝ (restrictedRoot a α : E)).comp (a ⊓ Lᗮ).subtypeL
  let v : ↥(a ⊓ Lᗮ) := ⟨restrictedRoot a α, (restrictedRoot a α).property, active_mem hle hα⟩
  have hv : φ v ≠ 0 := by
    change ⟪(restrictedRoot a α : E), (restrictedRoot a α : E)⟫ ≠ 0
    exact inner_self_ne_zero.mpr (fun h => hn (Subtype.ext h))
  have hs : Function.Surjective φ.toLinearMap := by
    intro t
    exact ⟨(t / φ v) • v, by change φ _ = t; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have he : Module.finrank ℝ ↥(a ⊓ Lᗮ) = Module.finrank ℝ ℝ := by simpa using hr
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  exact hf.comp_equiv (LinearEquiv.ofBijective φ.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv

theorem estimate_constant (L a : Submodule ℝ E) (c : ℂ) :
    AnalyticEstimate (fun _ : ↥(a ⊓ Lᗮ) => c) :=
  AnalyticEstimate.of_polynomial analyticOnNhd_const (C := ‖c‖) (d := 0) (by simp)

theorem estimate_single (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hn : restrictedRoot a α ≠ 0) (hb : AnalyticEstimate (b α)) (hL : L ∈ leviSpaces R a) :
    AnalyticEstimate (polynomial R a {α} b L) := by
  obtain ⟨hS, ha', hz⟩ := subsystem_geometry hR ha hL
  unfold polynomial
  refine AnalyticEstimate.sum _ fun J hJ => ?_
  obtain ⟨hj, hs⟩ := Finset.subset_inter_iff.mp (Finset.mem_powerset.mp hJ)
  by_cases hj' : J = ∅
  · subst J
    simp only [Finset.prod_empty, one_mul]
    exact estimate_constant _ _ _
  have he : J = {α} := Finset.eq_singleton_iff_unique_mem.mpr (by
    obtain ⟨β, hβ⟩ := Finset.nonempty_iff_ne_empty.mpr hj'
    obtain rfl := Finset.mem_singleton.mp (hj hβ)
    exact ⟨hβ, fun _ h => Finset.mem_singleton.mp (hj h)⟩)
  subst J
  simp only [Finset.prod_singleton]
  by_cases hd : ({α} : Finset E).card = Module.finrank ℝ (relativeSpace (subsystem R L) a)
  · have hr : Module.finrank ℝ ↥(a ⊓ Lᗮ) = 1 := by
      rw [← hz]
      exact hd.symm.trans (Finset.card_singleton α)
    have ht := estimate_coord ((mem_leviSpaces_iff hR ha L).mp hL).1
      (hs (Finset.mem_singleton_self α)) hn hr hb
    simp only [mul_comm _ (coefficient _ _ _)]
    exact ht.const_mul _
  · simp only [wall_degree hS ha' hs hd, mul_zero]
    exact AnalyticEstimate.zero

end Single

/-- A normalized affine factor with prescribed derivative in the shift. -/
def affine (a : Submodule ℝ E) (b : E → ℝ → ℂ) (x β : E) (v : ℝ) : ℂ :=
  1 + v • b β (coord a x β)

private theorem affine_deriv (a : Submodule ℝ E) (b : E → ℝ → ℂ) (x β : E) :
    HasDerivAt (affine a b x β) (b β (coord a x β)) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (b β (coord a x β))).const_add (1 : ℂ)
  rw [one_smul] at h
  exact h

variable {S U : Finset E}

theorem affine_normalized (hP : P ∈ parabolics R a) (hT : T ⊆ P)
    (b : E → ℝ → ℂ) (x : E) (S : Finset E) :
    Normalized S a (T ∩ S) (fun _ _ => 1) (affine a b x) := by
  intro β hβ
  obtain ⟨ht, hs⟩ := Finset.mem_inter.mp hβ
  exact ⟨hs, (chamber_root hP (hT ht)).2, differentiableAt_const _, rfl,
    (affine_deriv a b x β).differentiableAt, by simp [affine]⟩

theorem affine_project (hs : S = subsystem R (centralSpace S)) (hle : L ≤ a)
    (hz : centralSpace S ≤ L) (b : E → ℝ → ℂ) (x : E) :
    rootLimits S a (T ∩ S) (fun _ _ => 1) (affine a b x) L =
      values a (polynomial R a T b) x L := by
  have hsub : subsystem R L ⊆ S := by rw [hs]; exact subsystem_anti hz
  unfold rootLimits values polynomial
  rw [subsystem_nested hs hz, Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
  unfold derivativeSum
  refine Finset.sum_congr rfl fun J hJ => ?_
  congr 1
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hm := (Finset.mem_inter.mp (Finset.mem_powerset.mp hJ hβ)).2
  rw [(affine_deriv a b x β).deriv, deriv_const, sub_zero, coord_project hle hm]

theorem affine_limits (hP : P ∈ parabolics R a) (hT : T ⊆ P)
    (hS : IsRootSet S) (ha : IsLeviSpace S a) (hs : S = subsystem R (centralSpace S))
    (b : E → ℝ → ℂ) (x : E) :
    HasLimits S a (rootProduct a (T ∩ S) (fun _ _ => 1) (affine a b x))
      (values a (polynomial R a T b) x) := by
  intro L hL y hy
  obtain ⟨hle, hlevi⟩ := (mem_leviSpaces_iff hS ha L).mp hL
  rw [← affine_project hs hle (centralSpace_le_of_isLeviSpace hlevi)]
  exact rootProduct_limits hS ha (affine_normalized hP hT b x S) L hL y hy

theorem polynomial_union (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hT : T ⊆ P) (hU : U ⊆ P) (hd : Disjoint T U)
    (b : E → ℝ → ℂ) (hL : L ∈ leviSpaces R a) :
    polynomial R a (T ∪ U) b L =
      combine R a (polynomial R a T b) (polynomial R a U b) L := by
  funext x
  obtain ⟨hS, ha', hz⟩ := subsystem_geometry hR ha hL
  let S := subsystem R L
  have hs : S = subsystem R (centralSpace S) := by rw [show centralSpace S = L from hz]
  have hle := ((mem_leviSpaces_iff hR ha L).mp hL).1
  have hn := affine_normalized hP (Finset.union_subset hT hU) b x S
  have he := affine_project (T := T ∪ U) hs hle hz.le b x
  rw [values_self] at he
  have hk := rootLimits_centralSpace hS ha' hn
  rw [show centralSpace S = L from hz] at hk
  have hdis : Disjoint (T ∩ S) (U ∩ S) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hd
  have hprod : rootProduct a ((T ∪ U) ∩ S) (fun _ _ => 1) (affine a b x) =
      familyMul a (rootProduct a (T ∩ S) (fun _ _ => 1) (affine a b x))
        (rootProduct a (U ∩ S) (fun _ _ => 1) (affine a b x)) := by
    funext Q Λ
    unfold rootProduct familyMul
    rw [Finset.union_inter_distrib_right, Finset.prod_union hdis]
  rw [hprod, coefficient_mul hS ha' (affine_limits hP hT hS ha' hs b x)
    (affine_limits hP hU hS ha' hs b x)] at hk
  exact he.symm.trans hk

variable [MeasurableSpace E] [BorelSpace E]

/-- One weighted one-dimensional estimate per active root suffices. -/
theorem estimate_polynomial (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hT : T ⊆ P) (hb : ∀ β ∈ T, AnalyticEstimate (b β)) :
    ∀ L ∈ leviSpaces R a, AnalyticEstimate (polynomial R a T b L) := by
  induction T using Finset.induction_on with
  | empty =>
    intro L _
    unfold polynomial
    simp only [Finset.empty_inter, Finset.powerset_empty, Finset.sum_singleton,
      Finset.prod_empty, one_mul]
    exact estimate_constant _ _ _
  | @insert β T hβ ih =>
    have hp := hT (Finset.mem_insert_self β T)
    have ht : T ⊆ P := fun _ h => hT (Finset.mem_insert_of_mem h)
    have hi := ih ht (fun γ hγ => hb γ (Finset.mem_insert_of_mem hγ))
    intro L hL
    rw [← Finset.singleton_union, polynomial_union hR ha hP (Finset.singleton_subset_iff.mpr hp)
      ht (Finset.disjoint_singleton_left.mpr hβ) b hL]
    exact estimate_combine hR ha (fun _ => estimate_single hR ha (chamber_root hP hp).2
      (hb β (Finset.mem_insert_self β T))) hi hL

variable {D : E → Set ℝ} {r s : Factors E}

/-- A scalar estimate on each regular domain with analytic continuation
across its exceptional parameters. -/
def SlopeEstimate (P : Finset E) (D : E → Set ℝ) (d b : E → ℝ → ℂ) : Prop :=
  ∀ β ∈ P, AnalyticEstimate (b β) ∧ Set.EqOn (d β) (b β) (D β)

/-- Difference of the two half-shift derivatives in the local coefficient. -/
def localSlope (s : Factors E) (β : E) (t : ℝ) : ℂ :=
  deriv (fun v : ℝ => shift (s.neg β) t (v / 2)) 0 -
    deriv (fun v : ℝ => shift (s.pos β) t (v / 2)) 0

/-- Derivative of the reciprocal full shift in the fixed-parabolic term. -/
def fixedSlope (r : Factors E) (β : E) (t : ℝ) : ℂ :=
  deriv (fun v => (shift (r.pos β) t v)⁻¹) 0

theorem extends_raw (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hb : SlopeEstimate P D (localSlope s) b) :
    Extends R a D (raw R a P s) (polynomial R a P b) := by
  intro L hL
  refine ⟨estimate_polynomial hR ha hP le_rfl (fun β hβ => (hb β hβ).1) L hL, ?_⟩
  intro x hx
  have h := regular_coordinate hP ((mem_leviSpaces_iff hR ha L).mp hL).1 hx
  refine Finset.sum_congr rfl fun J hJ => congrArg (· * _) ?_
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hi := Finset.mem_powerset.mp hJ hβ
  exact (hb β (Finset.mem_inter.mp hi).1).2 (h β hi)

theorem extends_fixed (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hb : SlopeEstimate P D (fixedSlope r) b) :
    Extends R a D (fixed R a P r) (polynomial R a P b) := by
  intro L hL
  refine ⟨estimate_polynomial hR ha hP le_rfl (fun β hβ => (hb β hβ).1) L hL, ?_⟩
  intro x hx
  have h := regular_coordinate hP ((mem_leviSpaces_iff hR ha L).mp hL).1 hx
  refine Finset.sum_congr rfl fun J hJ => congrArg (· * _) ?_
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hi := Finset.mem_powerset.mp hJ hβ
  rw [deriv_const, sub_zero]
  exact (hb β (Finset.mem_inter.mp hi).1).2 (h β hi)

/-- Reduction of the outside estimate to one-dimensional hypotheses for
the included places and the global fixed-parabolic term. -/
theorem estimate_rank_one (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hD : ∀ β ∈ R, IsOpen (D β) ∧ Dense (D β))
    (hr : Regular P D r) (hs : Regular P D s) (he : Reciprocal P D (r.mul s))
    {c : E → ℝ → ℂ} (hb : SlopeEstimate P D (localSlope s) b)
    (hc : SlopeEstimate P D (fixedSlope (r.mul s)) c) :
    Extends R a D (raw R a P r) (continuation R a D (raw R a P r)) :=
  estimate_of_extensions hR ha hP hD hr hs he (extends_raw hR ha hP hb)
    (extends_fixed hR ha hP hc)

end OutsideRatios
end Langlands.TraceFormula.Ordinary
