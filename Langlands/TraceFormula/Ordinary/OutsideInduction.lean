import Langlands.TraceFormula.Ordinary.OutsideCorrection
import Langlands.TraceFormula.Ordinary.OutsideEstimate
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Baire.Lemmas

/-! # Analytic continuation on the unitary axis by induction over Levi spaces -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.OutsideEstimate

open OutsideSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R S : Finset E} {a L U : Submodule ℝ E}

/-- One function on each imaginary dual modulo the centre, in Riesz coordinates. -/
abbrev Coefficients (a : Submodule ℝ E) := ∀ L : Submodule ℝ E, ↥(a ⊓ Lᗮ) → ℂ

/-- Evaluation on the projected parameter. -/
def values (a : Submodule ℝ E) (p : Coefficients a) (x : E) (L : Submodule ℝ E) : ℂ :=
  p L ((a ⊓ Lᗮ).orthogonalProjectionOnto x)

@[simp] theorem values_self (p : Coefficients a) (x : ↥(a ⊓ Lᗮ)) :
    values a p (x : E) L = p L x := by
  rw [values, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Require regularity separately in each active root coordinate. -/
def regularSet (R : Finset E) (a : Submodule ℝ E) (D : E → Set ℝ) (L : Submodule ℝ E) :
    Set ↥(a ⊓ Lᗮ) :=
  {x | ∀ α ∈ R, restrictedRoot a α ≠ 0 → (restrictedRoot a α : E) ∈ Lᗮ →
    ⟪(restrictedRoot a α : E), (x : E)⟫ ∈ D α}

theorem regularSet_project {D : E → Set ℝ} (hle : L ≤ U) {x : ↥(a ⊓ Lᗮ)}
    (hx : x ∈ regularSet R a D L) :
    (a ⊓ Uᗮ).orthogonalProjectionOnto (x : E) ∈ regularSet R a D U := by
  intro α hα hn hu
  let v : ↥(a ⊓ Uᗮ) := ⟨restrictedRoot a α, (restrictedRoot a α).property, hu⟩
  change ⟪v, (a ⊓ Uᗮ).orthogonalProjectionOnto (x : E)⟫ ∈ D α
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hx α hα hn (Submodule.orthogonal_le hle hu)

theorem dense_regularSet {D : E → Set ℝ} (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α))
    (a L : Submodule ℝ E) : Dense (regularSet R a D L) := by
  let T := R.filter fun α => restrictedRoot a α ≠ 0 ∧ (restrictedRoot a α : E) ∈ Lᗮ
  let φ (α : E) := (innerSL ℝ (restrictedRoot a α : E)).comp (a ⊓ Lᗮ).subtypeL
  have he : regularSet R a D L = ⋂ α ∈ (T : Set E), (φ α) ⁻¹' D α := by
    ext x
    simp only [regularSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_coe,
      T, Finset.mem_filter, and_imp, φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Submodule.subtypeL_apply]
  rw [he]
  refine dense_biInter_of_isOpen (fun α hα => ((hD α (Finset.mem_filter.mp hα).1).1).preimage
    (φ α).continuous) T.finite_toSet.countable fun α hα => ?_
  obtain ⟨hm, hn, hu⟩ := Finset.mem_filter.mp hα
  refine (hD α hm).2.preimage ((φ α).isOpenMap ?_)
  let v : ↥(a ⊓ Lᗮ) := ⟨restrictedRoot a α, (restrictedRoot a α).property, hu⟩
  have hv : φ α v ≠ 0 := (real_inner_self_pos.mpr hn).ne'
  intro t
  exact ⟨(t / φ α v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

/-- Extend values from the regular parameters by their limit there. -/
def continuation (R : Finset E) (a : Submodule ℝ E) (D : E → Set ℝ) (p : Coefficients a) :
    Coefficients a := fun L x => limUnder (𝓝[regularSet R a D L] x) (p L)

theorem continuation_eq {D : E → Set ℝ} (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α))
    (p : Coefficients a) {g : ↥(a ⊓ Lᗮ) → ℂ} (hg : Continuous g)
    (he : Set.EqOn (p L) g (regularSet R a D L)) : continuation R a D p L = g := by
  funext x
  have : (𝓝[regularSet R a D L] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_regularSet hD a L x)
  exact (((hg.tendsto x).mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun _ hy => (he hy).symm)).limUnder_eq

theorem levi_of_subset (hs : S ⊆ R) (hL : IsLeviSpace S L) : IsLeviSpace R L := by
  obtain ⟨y, hy⟩ := exists_regular_point R L
  have hys : IsRegular S L y := ⟨hy.1, fun α hα => hy.2 α (hs hα)⟩
  refine ⟨y, le_antisymm ?_ ?_⟩
  · intro x hx
    refine mem_leviSpaceOf_iff.mpr fun α hα he => ?_
    have hr := not_ne_iff.mp (fun hn => hy.2 α hα hn he)
    exact (restrictedRoot_eq_zero_iff_forall_inner L α).mp hr x hx
  · rw [hL.eq_leviSpaceOf_of_regular hys]
    exact fun _ hx => mem_leviSpaceOf_iff.mpr fun α hα => mem_leviSpaceOf_iff.mp hx α (hs hα)

/-- A generic parameter has face limits and a reciprocal global product as in (3.10).
The fixed parabolic may depend on the ambient Levi. -/
def HasComparison (S : Finset E) (a : Submodule ℝ E) (p q g : Coefficients a) (x : E) : Prop :=
  ∃ (P : Finset E) (f : E → ℝ → ℂ) (c d : Family a) (r : Submodule ℝ E → ℂ),
    P ∈ parabolics S a ∧ (∀ α ∈ P, DifferentiableAt ℝ (f α) 0 ∧ f α 0 = 1) ∧
    HasLimits S a c (values a p x) ∧ HasLimits S a d (values a q x) ∧
    HasLimits S a (fixedShift a P f) r ∧ values a q x a = 1 ∧
    r (centralSpace S) = values a g x (centralSpace S) ∧
    ∀ᶠ u in approach S a, ∀ Q ∈ parabolics S a,
      c Q (innerSL ℝ u) * d Q (innerSL ℝ u) = halfShift a P f Q (innerSL ℝ u)

/-- The contribution with the outside Levi strictly below the ambient group. -/
def lower (S : Finset E) (a : Submodule ℝ E) (p q : Coefficients a)
    (x : relativeSpace S a) : ℂ :=
  ∑ U ∈ (leviSpaces S a).erase (centralSpace S), ∑ W ∈ leviSpaces S a,
    (dCoeff S a U W : ℂ) * values a p x U * values a q x W

theorem HasComparison.eq_sub (hS : IsRootSet S) (ha : IsLeviSpace S a)
    {p q g : Coefficients a} {x : relativeSpace S a} (h : HasComparison S a p q g x) :
    p (centralSpace S) x = g (centralSpace S) x - lower S a p q x := by
  obtain ⟨P, f, c, d, r, hP, hf, hc, hd, hg, hqa, hr, he⟩ := h
  have hrec := recursion_of_halfShift hS ha hP hf hc hd hg hqa he
  rw [hr, values_self (L := centralSpace S) p x, values_self (L := centralSpace S) g x] at hrec
  exact hrec

variable [MeasurableSpace E] [BorelSpace E]

theorem estimate_lower (hS : IsRootSet S) (ha : IsLeviSpace S a)
    {p q : Coefficients a}
    (hp : ∀ U ∈ (leviSpaces S a).erase (centralSpace S), AnalyticEstimate (p U))
    (hq : ∀ W ∈ leviSpaces S a, AnalyticEstimate (q W)) :
    AnalyticEstimate (lower S a p q) := by
  unfold lower
  refine AnalyticEstimate.sum _ fun U hU => AnalyticEstimate.sum _ fun W hW => ?_
  have hu := ((mem_leviSpaces_iff hS ha U).mp (Finset.mem_of_mem_erase hU)).2
  have hw := ((mem_leviSpaces_iff hS ha W).mp hW).2
  exact estimate_summand (f := p U) (g := q W) (V := relativeSpace S a)
    (inf_le_inf_left _ (Submodule.orthogonal_le (centralSpace_le_of_isLeviSpace hu)))
    (inf_le_inf_left _ (Submodule.orthogonal_le (centralSpace_le_of_isLeviSpace hw)))
    (fun _ => ⟨hp U hU, hq W hW⟩)

private theorem induction_step (hS : IsRootSet S) (ha : IsLeviSpace S a)
    {D : E → Set ℝ} (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α))
    {p q g : Coefficients a}
    (hq : ∀ W ∈ leviSpaces S a, AnalyticEstimate (q W))
    (hg : AnalyticEstimate (g (centralSpace S)))
    (hc : ∀ x ∈ regularSet R a D (centralSpace S), HasComparison S a p q g x)
    (ih : ∀ U ∈ (leviSpaces S a).erase (centralSpace S),
      AnalyticEstimate (continuation R a D p U) ∧
      Set.EqOn (p U) (continuation R a D p U) (regularSet R a D U)) :
    AnalyticEstimate (continuation R a D p (centralSpace S)) ∧
      Set.EqOn (p (centralSpace S)) (continuation R a D p (centralSpace S))
        (regularSet R a D (centralSpace S)) := by
  let F := fun x : relativeSpace S a =>
    g (centralSpace S) x - lower S a (continuation R a D p) q x
  have hF : AnalyticEstimate F :=
    hg.sub (estimate_lower hS ha (fun U hU => (ih U hU).1) hq)
  have he : Set.EqOn (p (centralSpace S)) F (regularSet R a D (centralSpace S)) := by
    intro x hx
    rw [HasComparison.eq_sub (x := x) hS ha (hc x hx)]
    refine congrArg (g (centralSpace S) x - ·) ?_
    refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun W _ => ?_
    have hu := ((mem_leviSpaces_iff hS ha U).mp (Finset.mem_of_mem_erase hU)).2
    have hu' := regularSet_project (centralSpace_le_of_isLeviSpace hu) hx
    unfold values
    rw [(ih U hU).2 hu']
  rw [continuation_eq hD p hF.1.continuous he]
  exact ⟨hF, he⟩

/-- The analytic induction in Lemma 3.2. Only the local and fixed-parabolic
coefficients carry an estimate hypothesis. The outside coefficients are specified
by their face limits on the regular sets. -/
theorem estimate_continuation (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {D : E → Set ℝ} (hD : ∀ α ∈ R, IsOpen (D α) ∧ Dense (D α))
    {p q g : Coefficients a}
    (hq : ∀ W ∈ leviSpaces R a, AnalyticEstimate (q W))
    (hg : ∀ L ∈ leviSpaces R a, AnalyticEstimate (g L))
    (hc : ∀ y : a, let S := leviRoots R (posSet R (y : E))
      ∀ x ∈ regularSet R a D (centralSpace S), HasComparison S a p q g x) :
    ∀ L ∈ leviSpaces R a, AnalyticEstimate (continuation R a D p L) ∧
      Set.EqOn (p L) (continuation R a D p L) (regularSet R a D L) := by
  intro L hL
  induction he : Module.finrank ℝ a - Module.finrank ℝ L using Nat.strong_induction_on
      generalizing L with
  | h n ih =>
    obtain ⟨hle, hlevi⟩ := (mem_leviSpaces_iff hR ha L).mp hL
    obtain ⟨y, hy⟩ := exists_regular_point R L
    let y' : a := ⟨y, hle hy.1⟩
    let S := leviRoots R (posSet R y)
    have hS : IsRootSet S := isRootSet_leviRoots_posSet hR y
    have ha' : IsLeviSpace S a := isLeviSpace_leviRoots ha y'
    have hz : centralSpace S = L := by
      unfold centralSpace S
      rw [leviRoots_posSet_eq_filter hR]
      exact leviSpaceOf_eq_of_isRegular hlevi hy
    have hsub : leviSpaces S a ⊆ leviSpaces R a := by
      intro W hW
      obtain ⟨hw, hw'⟩ := (mem_leviSpaces_iff hS ha' W).mp hW
      exact (mem_leviSpaces_iff hR ha W).mpr
        ⟨hw, levi_of_subset (show S ⊆ R from Finset.filter_subset _ _) hw'⟩
    have hstep := induction_step hS ha' hD (fun W hW => hq W (hsub hW))
      (hg _ (hsub (centralSpace_mem_leviSpaces hS ha'))) (hc y')
    rw [← hz]
    apply hstep
    intro U hU
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hU
    obtain ⟨hua, hUL⟩ := (mem_leviSpaces_iff hS ha' U).mp hmem
    have hlt : L < U := hz ▸ lt_of_le_of_ne (centralSpace_le_of_isLeviSpace hUL) (Ne.symm hne)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_mono hua
    exact ih _ (show Module.finrank ℝ a - Module.finrank ℝ U < n by omega) U (hsub hmem) rfl

end Langlands.TraceFormula.Ordinary.OutsideEstimate
