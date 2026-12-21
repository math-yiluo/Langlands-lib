import Langlands.TraceFormula.Ordinary.OutsideInduction
import Langlands.TraceFormula.Ordinary.OutsideRootFactors

/-! # Half-shift ratios and their coefficients at regular spectral parameters -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R S P : Finset E} {a L : Submodule ℝ E} {D : E → Set ℝ}

/-- Both directions of a rank-one normalizing factor, using the coordinate
positive in the chosen reference chamber for both functions. -/
structure Factors (E : Type*) where
  pos : E → ℝ → ℂ
  neg : E → ℝ → ℂ

/-- Regularity on the chosen one-dimensional domains. -/
def Regular (P : Finset E) (D : E → Set ℝ) (r : Factors E) : Prop :=
  ∀ α ∈ P, ∀ t ∈ D α, DifferentiableAt ℝ (r.pos α) t ∧ r.pos α t ≠ 0 ∧
    DifferentiableAt ℝ (r.neg α) t ∧ r.neg α t ≠ 0

/-- The real coordinate in the direction of a restricted root. -/
def coord (a : Submodule ℝ E) (x α : E) : ℝ := ⟪(restrictedRoot a α : E), x⟫

/-- Ratio under translation, with the base point in the denominator. -/
def shift (r : ℝ → ℂ) (t u : ℝ) : ℂ := (r t)⁻¹ * r (t + u)

/-- Shift each one-dimensional factor by half the root coordinate of the increment. -/
def half (a : Submodule ℝ E) (r : E → ℝ → ℂ) (x α : E) (v : ℝ) : ℂ :=
  shift (r α) (coord a x α) (v / 2)

/-- The chamber family (3.7) in rank-one product coordinates. -/
def family (a : Submodule ℝ E) (P : Finset E) (r : Factors E) (x : E) : Family a :=
  rootProduct a P (half a r.pos x) (half a r.neg x)

/-- The value from the derivative formula for (3.8), used at regular parameters. -/
def raw (R : Finset E) (a : Submodule ℝ E) (P : Finset E) (r : Factors E) : Coefficients a :=
  fun L x => rootLimits R a P (half a r.pos x) (half a r.neg x) L

variable {r s : Factors E} {x : E}

theorem shift_normalized {f : ℝ → ℂ} {t : ℝ} (hd : DifferentiableAt ℝ f t) (hn : f t ≠ 0) :
    DifferentiableAt ℝ (shift f t) 0 ∧ shift f t 0 = 1 := by
  refine ⟨?_, by simp [shift, hn]⟩
  unfold shift
  exact differentiableAt_const _ |>.mul (DifferentiableAt.comp 0 (g := f)
    (f := fun u => t + u) (by simpa using hd) (by fun_prop))

theorem half_normalized {f : E → ℝ → ℂ} {α : E}
    (hd : DifferentiableAt ℝ (f α) (coord a x α)) (hn : f α (coord a x α) ≠ 0) :
    DifferentiableAt ℝ (half a f x α) 0 ∧ half a f x α 0 = 1 := by
  obtain ⟨hd', h0⟩ := shift_normalized hd hn
  unfold half
  exact ⟨DifferentiableAt.comp 0 (g := shift (f α) (coord a x α)) (f := fun v : ℝ => v / 2)
    (by simpa using hd') (by fun_prop), by simpa using h0⟩

theorem chamber_root (hP : P ∈ parabolics R a) {α : E} (hα : α ∈ P) :
    α ∈ R ∧ restrictedRoot a α ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hP
  obtain ⟨hm, hpos⟩ := mem_posSet.mp hα
  exact ⟨hm, fun he => hpos.ne' ((restrictedRoot_eq_zero_iff_forall_inner a α).mp he y hy.1)⟩

theorem active_mem {α : E} (hle : L ≤ a) (hα : α ∈ subsystem R L) :
    (restrictedRoot a α : E) ∈ Lᗮ := by
  have hr := (Finset.mem_filter.mp hα).2
  exact (L.mem_orthogonal' _).mpr fun y hy => by
    rw [inner_restrictedRoot (hle hy)]
    exact (restrictedRoot_eq_zero_iff_forall_inner L α).mp hr y hy

theorem coord_project {α : E} (hle : L ≤ a) (hα : α ∈ subsystem R L) (x : E) :
    coord a ((a ⊓ Lᗮ).orthogonalProjectionOnto x) α = coord a x α := by
  let v : ↥(a ⊓ Lᗮ) := ⟨restrictedRoot a α, (restrictedRoot a α).property, active_mem hle hα⟩
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v x

theorem subsystem_anti (hle : L ≤ a) : subsystem R a ⊆ subsystem R L := by
  intro α hα
  obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hα
  exact Finset.mem_filter.mpr ⟨hm, (restrictedRoot_eq_zero_iff_forall_inner L α).mpr fun y hy =>
    (restrictedRoot_eq_zero_iff_forall_inner a α).mp hz y (hle hy)⟩

theorem subsystem_nested (hs : S = subsystem R (centralSpace S)) (hle : centralSpace S ≤ L) :
    subsystem S L = subsystem R L := by
  ext α
  rw [subsystem, Finset.mem_filter]
  constructor
  · rintro ⟨hm, hz⟩
    rw [hs] at hm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, hz⟩
  · intro hm
    exact ⟨hs.symm ▸ subsystem_anti hle hm, (Finset.mem_filter.mp hm).2⟩

theorem face_subsystem (hR : IsRootSet R) (y : E) :
    let S := leviRoots R (posSet R y)
    S = subsystem R (centralSpace S) := by
  have he : centralSpace (leviRoots R (posSet R y)) = leviSpaceOf R y := by
    unfold centralSpace
    rw [leviRoots_posSet_eq_filter hR]
    rfl
  dsimp only
  rw [he, subsystem_eq hR (isRegular_leviSpaceOf y)]

theorem Regular.normalized (hr : Regular P D r) (hP : P ∈ parabolics S a)
    (hx : ∀ α ∈ P, coord a x α ∈ D α) :
    Normalized S a P (half a r.pos x) (half a r.neg x) := by
  intro α hα
  obtain ⟨hm, hn⟩ := chamber_root hP hα
  obtain ⟨hp, hp0, hd, hd0⟩ := hr α hα _ (hx α hα)
  obtain ⟨hp', hp0'⟩ := half_normalized hp hp0
  exact ⟨hm, hn, hp', hp0', half_normalized hd hd0⟩

theorem rootLimits_project (hs : S = subsystem R (centralSpace S))
    (hle : L ≤ a) (hz : centralSpace S ≤ L) (r : Factors E) (x : E) :
    rootLimits S a (P ∩ S) (half a r.pos x) (half a r.neg x) L =
      values a (raw R a P r) x L := by
  have hsub : subsystem R L ⊆ S := by rw [hs]; exact subsystem_anti hz
  unfold values raw rootLimits
  rw [subsystem_nested hs hz, Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
  unfold derivativeSum
  refine Finset.sum_congr rfl fun J hJ => ?_
  congr 1
  refine Finset.prod_congr rfl fun α hα => ?_
  have hm := (Finset.mem_inter.mp (Finset.mem_powerset.mp hJ hα)).2
  unfold half
  rw [coord_project hle hm]

theorem family_limits (hS : IsRootSet S) (ha : IsLeviSpace S a)
    (hs : S = subsystem R (centralSpace S))
    (hn : Normalized S a (P ∩ S) (half a r.pos x) (half a r.neg x)) :
    HasLimits S a (family a (P ∩ S) r x) (values a (raw R a P r) x) := by
  intro L hL y hy
  obtain ⟨hle, hlevi⟩ := (mem_leviSpaces_iff hS ha L).mp hL
  rw [← rootLimits_project hs hle (centralSpace_le_of_isLeviSpace hlevi)]
  exact rootProduct_limits hS ha hn L hL y hy

/-- Pointwise factorization over two disjoint collections of places. -/
def Factors.mul (r s : Factors E) : Factors E :=
  ⟨fun α t => r.pos α t * s.pos α t, fun α t => r.neg α t * s.neg α t⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Regular.mul (hr : Regular P D r) (hs : Regular P D s) : Regular P D (r.mul s) := by
  intro α hα t ht
  obtain ⟨ha, hb, hc, hd⟩ := hr α hα t ht
  obtain ⟨he, hf, hg, hh⟩ := hs α hα t ht
  exact ⟨ha.mul he, mul_ne_zero hb hf, hc.mul hg, mul_ne_zero hd hh⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Regular.mono (hr : Regular P D r) {T : Finset E} (h : T ⊆ P) : Regular T D r :=
  fun α hα => hr α (h hα)

theorem family_mul (a : Submodule ℝ E) (P : Finset E) (r s : Factors E) (x : E) :
    family a P (r.mul s) x = familyMul a (family a P r x) (family a P s x) := by
  funext Q Λ
  unfold familyMul family rootProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  by_cases h : α ∈ Q <;> simp [h, half, Factors.mul, shift] <;> ring

/-- The full shift in the positive direction used by the fixed-parabolic comparison. -/
def full (a : Submodule ℝ E) (r : Factors E) (x α : E) : ℝ → ℂ :=
  shift (r.pos α) (coord a x α)

/-- Fixed-parabolic global coefficient on the reference chamber restricted to each Levi. -/
def fixed (R : Finset E) (a : Submodule ℝ E) (P : Finset E) (r : Factors E) : Coefficients a :=
  fun L x => rootLimits R a P (fun _ _ => 1) (fun α v => (full a r x α v)⁻¹) L

/-- Global rank-one functional equation on the regular coordinates. -/
def Reciprocal (P : Finset E) (D : E → Set ℝ) (r : Factors E) : Prop :=
  ∀ α ∈ P, ∀ t ∈ D α, r.neg α t = (r.pos α t)⁻¹

theorem full_normalized (hr : Regular P D r) (hx : ∀ α ∈ P, coord a x α ∈ D α) :
    ∀ α ∈ P, DifferentiableAt ℝ (full a r x α) 0 ∧ full a r x α 0 = 1 := by
  intro α hα
  obtain ⟨hd, hn, -⟩ := hr α hα _ (hx α hα)
  exact shift_normalized hd hn

theorem fixedShift_eq (a : Submodule ℝ E) (P : Finset E) (f : E → ℝ → ℂ) :
    fixedShift a P f = rootProduct a P (fun _ _ => 1) (fun α v => (f α v)⁻¹) := by
  funext Q Λ
  refine Finset.prod_congr rfl fun α _ => ?_
  by_cases h : α ∈ Q <;> simp [h]

theorem fixed_normalized {f : E → ℝ → ℂ} (hP : P ∈ parabolics S a)
    (hf : ∀ α ∈ P, DifferentiableAt ℝ (f α) 0 ∧ f α 0 = 1) :
    Normalized S a P (fun _ _ => 1) (fun α v => (f α v)⁻¹) := by
  intro α hα
  obtain ⟨hm, hn⟩ := chamber_root hP hα
  obtain ⟨hd, h0⟩ := hf α hα
  exact ⟨hm, hn, differentiableAt_const _, rfl, hd.inv (by simp [h0]), by simp [h0]⟩

theorem family_eq_halfShift (hP : P ∈ parabolics S a)
    (hD : ∀ α ∈ P, IsOpen (D α)) (he : Reciprocal P D r)
    (hx : ∀ α ∈ P, coord a x α ∈ D α) :
    ∀ᶠ u in approach S a, ∀ Q, family a P r x Q (innerSL ℝ u) =
      halfShift a P (full a r x) Q (innerSL ℝ u) := by
  have ht : ∀ᶠ u in approach S a, ∀ α ∈ P,
      coord a x α + innerSL ℝ u (restrictedRoot a α) / 2 ∈ D α := by
    refine (eventually_all_finset P).mpr fun α hα => ?_
    obtain ⟨hm, hn⟩ := chamber_root hP hα
    have h := (tendsto_root_coordinate hm hn).mono_right nhdsWithin_le_nhds
    have ht' := (h.div_const 2).const_add (coord a x α)
    rw [zero_div, add_zero] at ht'
    exact ht' ((hD α hα).mem_nhds (hx α hα))
  filter_upwards [ht] with u hu Q
  refine Finset.prod_congr rfl fun α hα => ?_
  by_cases h : α ∈ Q
  · simp [h, half, full]
  · simp only [h, ↓reduceIte, half, full, shift, he α hα _ (hx α hα), he α hα _ (hu α hα),
      mul_inv_rev, inv_inv, mul_comm]

theorem regular_coordinate (hP : P ∈ parabolics R a) (hle : L ≤ a)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a D L) :
    ∀ α ∈ P ∩ subsystem R L, coord a x α ∈ D α := by
  intro α hα
  obtain ⟨hp, hs⟩ := Finset.mem_inter.mp hα
  obtain ⟨hm, hn⟩ := chamber_root hP hp
  exact hx α hm hn (active_mem hle hs)

theorem comparison (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hD : ∀ α ∈ R, IsOpen (D α)) (hr : Regular P D r) (hs : Regular P D s)
    (he : Reciprocal P D (r.mul s)) (y : a) :
    let S := leviRoots R (posSet R (y : E))
    ∀ x ∈ regularSet R a D (centralSpace S),
      HasComparison S a (raw R a P r) (raw R a P s) (fixed R a P (r.mul s)) x := by
  intro S
  have hS : IsRootSet S := isRootSet_leviRoots_posSet hR _
  have ha' : IsLeviSpace S a := isLeviSpace_leviRoots ha y
  have hsub : S = subsystem R (centralSpace S) := face_subsystem hR _
  have hP' : P ∩ S ∈ parabolics S a := inter_leviRoots_mem_parabolics hP
  have hi : P ∩ S ⊆ P := Finset.inter_subset_left
  intro x hx
  have hx' : ∀ α ∈ P ∩ S, coord a x α ∈ D α := by
    have h := regular_coordinate hP (centralSpace_le_of_isLeviSpace ha') hx
    rwa [← hsub] at h
  have hnr := (hr.mono hi).normalized hP' hx'
  have hns := (hs.mono hi).normalized hP' hx'
  have hf := full_normalized ((hr.mul hs).mono hi) hx'
  have hnf := fixed_normalized hP' hf
  refine ⟨P ∩ S, full a (r.mul s) x, family a (P ∩ S) r x, family a (P ∩ S) s x,
    rootLimits S a (P ∩ S) (fun _ _ => 1) (fun α v => (full a (r.mul s) x α v)⁻¹),
    hP', hf, family_limits hS ha' hsub hnr, family_limits hS ha' hsub hns, ?_, ?_, ?_, ?_⟩
  · rw [fixedShift_eq]
    exact rootProduct_limits hS ha' hnf
  · rw [← rootLimits_project hsub le_rfl (centralSpace_le_of_isLeviSpace ha')]
    exact rootLimits_self hS ha' hns
  · rw [values_self (L := centralSpace S) _ x]
    unfold fixed rootLimits
    rw [subsystem_centralSpace, Finset.inter_assoc, Finset.inter_self]
    rw [← hsub]
  · have ht := family_eq_halfShift hP'
      (fun α hα => hD α (chamber_root hP (hi hα)).1) (fun α hα => he α (hi hα)) hx'
    filter_upwards [ht] with u hu Q _
    rw [family_mul] at hu
    exact hu Q

/-- Equation (3.8) at every regular parameter, for any ambient Levi. -/
theorem raw_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hr : Regular P D r) (hL : L ∈ leviSpaces R a)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a D L) :
    Tendsto (fun u : a => cM (subsystem R L) a (family a (P ∩ subsystem R L) r x)
      (innerSL ℝ u)) (approach (subsystem R L) a) (𝓝 (raw R a P r L x)) := by
  obtain ⟨hle, hlevi⟩ := (mem_leviSpaces_iff hR ha L).mp hL
  obtain ⟨y, hy⟩ := exists_regular_point R L
  have hS : IsRootSet (subsystem R L) := by
    rw [subsystem_eq hR hy]
    exact isRootSet_leviRoots_posSet hR _
  have ha' : IsLeviSpace (subsystem R L) a := by
    rw [subsystem_eq hR hy]
    exact isLeviSpace_leviRoots ha ⟨y, hle hy.1⟩
  have hp : P ∩ subsystem R L ∈ parabolics (subsystem R L) a := by
    rw [subsystem_eq hR hy]
    exact inter_leviRoots_mem_parabolics hP
  exact rootProduct_limit hS ha' ((hr.mono Finset.inter_subset_left).normalized hp
    (regular_coordinate hP hle hx))

theorem comparison_congr (hS : IsRootSet S) (ha : IsLeviSpace S a)
    {p q g q' g' : Coefficients a} (hc : HasComparison S a p q g x)
    (hq : ∀ W ∈ leviSpaces S a, values a q x W = values a q' x W)
    (hg : values a g x (centralSpace S) = values a g' x (centralSpace S)) :
    HasComparison S a p q' g' x := by
  obtain ⟨T, f, c, d, b, ht, hf, h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨T, f, c, d, b, ht, hf, h1, ?_, h3,
    (hq a (self_mem_leviSpaces hS ha)).symm.trans h4, h5.trans hg, h6⟩
  intro W hW y hy
  rw [← hq W hW]
  exact h2 W hW y hy

variable [MeasurableSpace E] [BorelSpace E]

/-- The estimates can be given on extensions of the input coefficients, even
if the ratios used to compute them are singular at exceptional parameters. -/
theorem estimate_of_extensions (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α))
    (hr : Regular P D r) (hs : Regular P D s) (he : Reciprocal P D (r.mul s))
    {q g : Coefficients a}
    (hq : ∀ L ∈ leviSpaces R a, AnalyticEstimate (q L) ∧
      Set.EqOn (raw R a P s L) (q L) (regularSet R a D L))
    (hg : ∀ L ∈ leviSpaces R a, AnalyticEstimate (g L) ∧
      Set.EqOn (fixed R a P (r.mul s) L) (g L) (regularSet R a D L)) :
    ∀ L ∈ leviSpaces R a, AnalyticEstimate (continuation R a D (raw R a P r) L) ∧
      Set.EqOn (raw R a P r L) (continuation R a D (raw R a P r) L) (regularSet R a D L) := by
  refine estimate_continuation hR ha hD (fun L hL => (hq L hL).1) (fun L hL => (hg L hL).1) ?_
  intro y S x hx
  have hS : IsRootSet S := isRootSet_leviRoots_posSet hR _
  have ha' : IsLeviSpace S a := isLeviSpace_leviRoots ha y
  have hsub : leviSpaces S a ⊆ leviSpaces R a := by
    intro W hW
    obtain ⟨hw, hw'⟩ := (mem_leviSpaces_iff hS ha' W).mp hW
    exact (mem_leviSpaces_iff hR ha W).mpr
      ⟨hw, levi_of_subset (show S ⊆ R from Finset.filter_subset _ _) hw'⟩
  refine comparison_congr hS ha' (comparison hR ha hP (fun α hα => (hD α hα).1)
    hr hs he y x hx) ?_ ?_
  · intro W hW
    have hle := centralSpace_le_of_isLeviSpace ((mem_leviSpaces_iff hS ha' W).mp hW).2
    exact (hq W (hsub hW)).2 (regularSet_project hle hx)
  · exact (hg _ (hsub (centralSpace_mem_leviSpaces hS ha'))).2
      (regularSet_project le_rfl hx)

/-- The estimate for the continued half-shift coefficients, using regularity of the
rank-one factors, the global functional equation and the two input estimates. -/
theorem estimate (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α)) (hr : Regular P D r) (hs : Regular P D s)
    (he : Reciprocal P D (r.mul s))
    (hq : ∀ L ∈ leviSpaces R a, AnalyticEstimate (raw R a P s L))
    (hg : ∀ L ∈ leviSpaces R a, AnalyticEstimate (fixed R a P (r.mul s) L)) :
    ∀ L ∈ leviSpaces R a, AnalyticEstimate (continuation R a D (raw R a P r) L) ∧
      Set.EqOn (raw R a P r L) (continuation R a D (raw R a P r) L) (regularSet R a D L) :=
  estimate_continuation hR ha hD hq hg
    (comparison hR ha hP (fun α hα => (hD α hα).1) hr hs he)

end Langlands.TraceFormula.Ordinary.OutsideRatios
