import Langlands.TraceFormula.Ordinary.OutsideRatios

/-! # Change of the finite set of places in the outside coefficients -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R P : Finset E} {a L : Submodule ℝ E} {D : E → Set ℝ} {r s : Factors E}

/-- The splitting sum on each Levi, evaluating both coefficients on projections. -/
def combine (R : Finset E) (a : Submodule ℝ E) (p q : Coefficients a) : Coefficients a :=
  fun L x => convolution (subsystem R L) a (values a p x) (values a q x)

theorem subsystem_geometry (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a) :
    IsRootSet (subsystem R L) ∧ IsLeviSpace (subsystem R L) a ∧
      centralSpace (subsystem R L) = L := by
  obtain ⟨hle, hlevi⟩ := (mem_leviSpaces_iff hR ha L).mp hL
  obtain ⟨y, hy⟩ := exists_regular_point R L
  rw [subsystem_eq hR hy]
  refine ⟨isRootSet_leviRoots_posSet hR y, isLeviSpace_leviRoots ha ⟨y, hle hy.1⟩, ?_⟩
  unfold centralSpace
  rw [leviRoots_posSet_eq_filter hR]
  exact leviSpaceOf_eq_of_isRegular hlevi hy

theorem subsystem_levi (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a)
    {U : Submodule ℝ E} (hU : U ∈ leviSpaces (subsystem R L) a) :
    U ∈ leviSpaces R a ∧ L ≤ U := by
  obtain ⟨hS, ha', hz⟩ := subsystem_geometry hR ha hL
  obtain ⟨hle, hu⟩ := (mem_leviSpaces_iff hS ha' U).mp hU
  exact ⟨(mem_leviSpaces_iff hR ha U).mpr
    ⟨hle, levi_of_subset (show subsystem R L ⊆ R from Finset.filter_subset _ _) hu⟩,
    hz ▸ centralSpace_le_of_isLeviSpace hu⟩

/-- Splitting the outside factor into the factor away from a larger set and the
product over the added places gives this identity on the common regular set. -/
theorem raw_mul (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hr : Regular P D r) (hs : Regular P D s) (hL : L ∈ leviSpaces R a) :
    Set.EqOn (raw R a P (r.mul s) L) (combine R a (raw R a P r) (raw R a P s) L)
      (regularSet R a D L) := by
  intro x hx
  obtain ⟨hS, ha', hz⟩ := subsystem_geometry hR ha hL
  have hsub : subsystem R L = subsystem R (centralSpace (subsystem R L)) := by rw [hz]
  have hp : P ∩ subsystem R L ∈ parabolics (subsystem R L) a := by
    obtain ⟨y, hy⟩ := exists_regular_point R L
    rw [subsystem_eq hR hy]
    exact inter_leviRoots_mem_parabolics hP
  have hx' := regular_coordinate hP ((mem_leviSpaces_iff hR ha L).mp hL).1 hx
  have hnr := (hr.mono Finset.inter_subset_left).normalized hp hx'
  have hns := (hs.mono Finset.inter_subset_left).normalized hp hx'
  apply tendsto_nhds_unique (raw_limit hR ha hP (hr.mul hs) hL hx)
  simp only [family_mul]
  exact (family_limits hS ha' hsub hnr).split (family_limits hS ha' hsub hns) hS ha'

private theorem shift_deriv_congr {f g : ℝ → ℂ} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    deriv (fun v : ℝ => shift f t (v / 2)) 0 = deriv (fun v : ℝ => shift g t (v / 2)) 0 := by
  have hid : Tendsto (fun v : ℝ => v) (𝓝 0) (𝓝 0) := tendsto_id
  have ht := (hid.div_const 2).const_add t
  rw [zero_div, add_zero] at ht
  apply EventuallyEq.deriv_eq
  filter_upwards [ht.eventually h] with v hv
  exact congrArg₂ (· * ·) (congrArg Inv.inv h.eq_of_nhds) hv

/-- A factorization need only hold on the regular domains. -/
theorem raw_congr (hP : P ∈ parabolics R a) (hle : L ≤ a)
    (hD : ∀ α ∈ R, IsOpen (D α))
    (he : ∀ α ∈ P, ∀ t ∈ D α, r.pos α t = s.pos α t ∧ r.neg α t = s.neg α t) :
    Set.EqOn (raw R a P r L) (raw R a P s L) (regularSet R a D L) := by
  intro x hx
  refine Finset.sum_congr rfl fun J hJ => congrArg (· * _) ?_
  refine Finset.prod_congr rfl fun α hα => ?_
  have hi := Finset.mem_powerset.mp hJ hα
  have hp := (Finset.mem_inter.mp hi).1
  have hd := (hD α (chamber_root hP hp).1).mem_nhds (regular_coordinate hP hle hx α hi)
  exact congrArg₂ (· - ·)
    (shift_deriv_congr (Filter.eventually_of_mem hd fun t ht => (he α hp t ht).2))
    (shift_deriv_congr (Filter.eventually_of_mem hd fun t ht => (he α hp t ht).1))

section Factors
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {ι : Type*} {b : ι → Factors E} {T : Finset ι}

/-- Signed product over a finite set of places. -/
def Factors.prod (T : Finset ι) (b : ι → Factors E) : Factors E :=
  ⟨fun α t => ∏ v ∈ T, (b v).pos α t, fun α t => ∏ v ∈ T, (b v).neg α t⟩

theorem Factors.prod_insert {v : ι} (hv : v ∉ T) (b : ι → Factors E) :
    Factors.prod (insert v T) b = (b v).mul (Factors.prod T b) := by
  simp [Factors.prod, Factors.mul, Finset.prod_insert hv]

theorem Regular.prod (hb : ∀ v ∈ T, Regular P D (b v)) : Regular P D (Factors.prod T b) := by
  induction T using Finset.induction_on with
  | empty =>
    intro α _ t _
    simp [Factors.prod]
  | @insert v T hv ih =>
    rw [Factors.prod_insert hv]
    exact (hb v (Finset.mem_insert_self v T)).mul
      (ih fun w hw => hb w (Finset.mem_insert_of_mem hw))

/-- Delete the second set of factors from the first by pointwise division. -/
def Factors.remove (r s : Factors E) : Factors E :=
  ⟨fun α t => r.pos α t / s.pos α t, fun α t => r.neg α t / s.neg α t⟩

theorem Regular.remove (hr : Regular P D r) (hs : Regular P D s) :
    Regular P D (r.remove s) := by
  intro α hα t ht
  obtain ⟨ha, hb, hc, hd⟩ := hr α hα t ht
  obtain ⟨he, hf, hg, hh⟩ := hs α hα t ht
  exact ⟨ha.div he hf, div_ne_zero hb hf, hc.div hg hh, div_ne_zero hd hh⟩

end Factors

variable [MeasurableSpace E] [BorelSpace E]

/-- Analytic extension with Arthur's weighted integrability estimate on every Levi. -/
def Extends (R : Finset E) (a : Submodule ℝ E) (D : E → Set ℝ) (p q : Coefficients a) : Prop :=
  ∀ L ∈ leviSpaces R a, AnalyticEstimate (q L) ∧ Set.EqOn (p L) (q L) (regularSet R a D L)

variable {p q : Coefficients a}

theorem estimate_combine (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hp : ∀ U ∈ leviSpaces R a, AnalyticEstimate (p U))
    (hq : ∀ W ∈ leviSpaces R a, AnalyticEstimate (q W)) (hL : L ∈ leviSpaces R a) :
    AnalyticEstimate (combine R a p q L) := by
  obtain ⟨-, -, hz⟩ := subsystem_geometry hR ha hL
  unfold combine convolution values
  refine AnalyticEstimate.sum _ fun U hU => AnalyticEstimate.sum _ fun W hW => ?_
  obtain ⟨hu, hlu⟩ := subsystem_levi hR ha hL hU
  obtain ⟨hw, hlw⟩ := subsystem_levi hR ha hL hW
  simp only [dCoeff, hz]
  exact estimate_summand
    (inf_le_inf_left _ (Submodule.orthogonal_le hlu))
    (inf_le_inf_left _ (Submodule.orthogonal_le hlw)) (fun _ => ⟨hp U hu, hq W hw⟩)

theorem Extends.mul (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hr : Regular P D r) (hs : Regular P D s)
    (hp : Extends R a D (raw R a P r) p) (hq : Extends R a D (raw R a P s) q) :
    Extends R a D (raw R a P (r.mul s)) (combine R a p q) := by
  intro L hL
  refine ⟨estimate_combine hR ha (fun U hU => (hp U hU).1) (fun W hW => (hq W hW).1) hL, ?_⟩
  intro x hx
  rw [raw_mul hR ha hP hr hs hL hx]
  refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun W hW => ?_
  obtain ⟨hu, hlu⟩ := subsystem_levi hR ha hL hU
  obtain ⟨hw, hlw⟩ := subsystem_levi hR ha hL hW
  unfold values
  rw [(hp U hu).2 (regularSet_project hlu hx), (hq W hw).2 (regularSet_project hlw hx)]

/-- Change of places at all spectral parameters, including singular ones. -/
theorem continuation_mul (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α)) (hr : Regular P D r) (hs : Regular P D s)
    (hp : Extends R a D (raw R a P r) p) (hq : Extends R a D (raw R a P s) q)
    (hL : L ∈ leviSpaces R a) :
    continuation R a D (raw R a P (r.mul s)) L = combine R a p q L := by
  obtain ⟨hc, he⟩ := Extends.mul hR ha hP hr hs hp hq L hL
  exact continuation_eq hD _ hc.1.continuous he

theorem Extends.continuation {f : Coefficients a} (h : Extends R a D f p)
    (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α)) :
    Extends R a D f (OutsideEstimate.continuation R a D f) := by
  intro L hL
  obtain ⟨hc, he⟩ := h L hL
  rw [continuation_eq hD f hc.1.continuous he]
  exact ⟨hc, he⟩

variable {ι : Type*} {b : ι → Factors E} {T : Finset ι}

/-- Iterate the two-factor argument to obtain the estimate for a finite set
from the single-place estimates. -/
theorem extends_prod (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α))
    (hb : ∀ v ∈ T, Regular P D (b v))
    (he : ∀ v ∈ T, ∃ q, Extends R a D (raw R a P (b v)) q) :
    Extends R a D (raw R a P (Factors.prod T b))
      (continuation R a D (raw R a P (Factors.prod T b))) := by
  induction T using Finset.induction_on with
  | empty =>
    have h : Extends R a D (raw R a P (Factors.prod ∅ b)) (raw R a P (Factors.prod ∅ b)) := by
      intro L _
      refine ⟨?_, fun _ _ => rfl⟩
      have hc (c : ℂ) : AnalyticEstimate (fun _ : ↥(a ⊓ Lᗮ) => c) :=
        AnalyticEstimate.of_polynomial analyticOnNhd_const (C := ‖c‖) (d := 0) (by simp)
      unfold raw half shift
      simp only [Factors.prod, Finset.prod_empty]
      exact hc _
    exact h.continuation hD
  | @insert v T hv ih =>
    obtain ⟨q, hq⟩ := he v (Finset.mem_insert_self v T)
    have hb' := fun w (hw : w ∈ T) => hb w (Finset.mem_insert_of_mem hw)
    have hi := ih hb' (fun w hw => he w (Finset.mem_insert_of_mem hw))
    rw [Factors.prod_insert hv]
    exact (Extends.mul hR ha hP (hb v (Finset.mem_insert_self v T))
      (Regular.prod hb') hq hi).continuation hD

/-- Enlarge the omitted set by `T`. The old continued coefficient is the
splitting sum for the new one and the coefficient on `T`. -/
theorem change (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α)) (hr : Regular P D r)
    (hb : ∀ v ∈ T, Regular P D (b v))
    (he : ∀ v ∈ T, ∃ q, Extends R a D (raw R a P (b v)) q)
    (hp : Extends R a D (raw R a P (r.remove (Factors.prod T b))) p)
    (hL : L ∈ leviSpaces R a) :
    continuation R a D (raw R a P r) L =
      combine R a p (continuation R a D (raw R a P (Factors.prod T b))) L := by
  have hs := Regular.prod hb
  obtain ⟨hc, heq⟩ := Extends.mul hR ha hP (hr.remove hs) hs hp
    (extends_prod hR ha hP hD hb he) L hL
  apply continuation_eq hD _ hc.1.continuous
  refine Set.EqOn.trans (raw_congr hP ((mem_leviSpaces_iff hR ha L).mp hL).1
    (fun α hα => (hD α hα).1) ?_) heq
  intro α hα t ht
  obtain ⟨-, hp', -, hn'⟩ := hs α hα t ht
  exact ⟨(div_mul_cancel₀ _ hp').symm, (div_mul_cancel₀ _ hn').symm⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios
