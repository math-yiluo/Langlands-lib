import Langlands.TraceFormula.Ordinary.OutsideInverse

/-! # Independence of the reference chamber for partial products -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped Topology ComplexConjugate RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

namespace PartialL

/-- Use the opposite weight with the coordinate measured along the opposite root.
Changing both signs preserves the scale. -/
def reverse (f : PartialL) : PartialL := { f.reflect with scale := f.scale, hs := f.hs }

theorem FiniteOrder.reverse {f : PartialL} (hf : f.FiniteOrder) : f.reverse.FiniteOrder :=
  hf.reflect

theorem reverse_line (f : PartialL) (s : ℂ) (t : ℝ) :
    f.reverse.line s (-t) = f.reflect.line s t := by simp [line, reverse, reflect]

theorem reverse_reflect_line (f : PartialL) (s : ℂ) (t : ℝ) :
    f.reverse.reflect.line s (-t) = f.line s t := by simp [line, reverse, reflect]

theorem reverse_reflect_value (f : PartialL) (s : ℂ) : f.reverse.reflect.value s = f.value s := by
  simp [reverse, reflect]

end PartialL

namespace Chamber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R P P' Q : Finset E} {a L : Submodule ℝ E}

/-- Extend the data for a reference chamber to roots of both signs. -/
def reorient (P : Finset E) (f : E → PartialL) (β : E) : PartialL :=
  if β ∈ P then f β else (f (-β)).reverse

theorem neg_mem_iff (hR : IsRootSet R) (hP : P ∈ parabolics R a) {β : E}
    (hb : β ∈ R) (hn : restrictedRoot a β ≠ 0) : -β ∈ P ↔ β ∉ P := by
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hP
  have he := hy.2 β hb hn
  rw [mem_posSet, mem_posSet, inner_neg_left, and_iff_right hb, and_iff_right (hR.neg_mem hb),
    not_lt, neg_pos]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h he⟩

theorem neg_not_mem (hP : P ∈ parabolics R a) {β : E} (hb : β ∈ P) : -β ∉ P := by
  obtain ⟨y, _, rfl⟩ := mem_parabolics_iff.mp hP
  intro h
  have hn := (mem_posSet.mp h).2
  rw [inner_neg_left, neg_pos] at hn
  exact hn.not_ge (mem_posSet.mp hb).2.le

private def toward (P : Finset E) (β : E) := if β ∈ P then β else -β

private theorem toward_mem (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hQ : Q ∈ parabolics R a) {β : E} (hb : β ∈ P ∩ subsystem R L) :
    toward Q β ∈ Q ∩ subsystem R L := by
  obtain ⟨hp, hs⟩ := Finset.mem_inter.mp hb
  obtain ⟨hr, hn⟩ := chamber_root hP hp
  unfold toward
  split
  · exact Finset.mem_inter.mpr ⟨by assumption, hs⟩
  · rename_i hq
    refine Finset.mem_inter.mpr ⟨(neg_mem_iff hR hQ hr hn).mpr hq, ?_⟩
    refine Finset.mem_filter.mpr ⟨hR.neg_mem hr, ?_⟩
    have he : restrictedRoot L β = 0 := (Finset.mem_filter.mp hs).2
    simpa only [restrictedRoot, map_neg, neg_eq_zero] using he

private theorem toward_left (hP : P ∈ parabolics R a) {β : E} (hb : β ∈ P) (Q : Finset E) :
    toward P (toward Q β) = β := by
  by_cases hq : β ∈ Q <;> simp [toward, hq, hb, neg_not_mem hP hb]

theorem finiteOrder_reorient (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hP' : P' ∈ parabolics R a) {f : E → PartialL} (hf : ∀ β ∈ P, (f β).FiniteOrder) :
    ∀ β ∈ P', (reorient P f β).FiniteOrder := by
  intro β hb
  obtain ⟨hr, hn⟩ := chamber_root hP' hb
  unfold reorient
  split
  · exact hf β (by assumption)
  · exact (hf _ ((neg_mem_iff hR hP hr hn).mpr (by assumption))).reverse

/-- Reindex the whole partial function by a second reference chamber. -/
theorem value_reorient (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hP' : P' ∈ parabolics R a) (hQ : Q ∈ parabolics (subsystem R L) a)
    (f : E → PartialL) {t : E → ℝ} (ht : ∀ β, t (-β) = -t β) (s : ℂ) :
    value (P ∩ subsystem R L) (select Q f (fun β => (f β).reflect)) t s =
    value (P' ∩ subsystem R L) (select Q (reorient P f) (fun β => (reorient P f β).reflect)) t s := by
  have hS : IsRootSet (subsystem R L) := by
    obtain ⟨y, hy⟩ := exists_regular_point R L
    rw [subsystem_eq hR hy]
    exact isRootSet_leviRoots_posSet hR _
  refine Finset.prod_bij' (fun β _ => toward P' β) (fun β _ => toward P β)
    (fun _ hb => toward_mem hR hP hP' hb) (fun _ hb => toward_mem hR hP' hP hb)
    (fun _ hb => toward_left hP (Finset.mem_inter.mp hb).1 _)
    (fun _ hb => toward_left hP' (Finset.mem_inter.mp hb).1 _) ?_
  intro β hb
  obtain ⟨hp, hs⟩ := Finset.mem_inter.mp hb
  have hn := neg_mem_iff hS hQ hs (chamber_root hP hp).2
  by_cases hp' : β ∈ P'
  · simp only [toward, ite_eq_left hp', select, reorient, ite_eq_left hp]
  · by_cases hq : β ∈ Q
    · simp only [toward, ite_eq_right hp', select, ite_eq_left hq,
        ite_eq_right (mt hn.mp (not_not.mpr hq)), reorient, ite_eq_right (neg_not_mem hP hp),
        neg_neg, ht, PartialL.reverse_reflect_line, PartialL.reverse_reflect_value]
    · simp only [toward, ite_eq_right hp', select, ite_eq_right hq, ite_eq_left (hn.mpr hq),
        reorient, ite_eq_right (neg_not_mem hP hp), neg_neg, ht, PartialL.reverse_line]
      rfl

private theorem family_reflect (a : Submodule ℝ E) (T : Finset E) (f : E → PartialL) (x : E) :
    family a T (partialRatios f) x = halfShift a T f (fun β => (f β).reflect) x := by
  rw [halfShift_eq]
  have he : pairedRatios f (fun β => (f β).reflect) = partialRatios f := by
    simp only [pairedRatios, partialRatios, show (fun β => (f β).reflect.ratio) =
      (fun β t => conj ((f β).ratio t)) from funext fun β => funext (f β).reflect_ratio]
  rw [he]

theorem cM_reorient (hR : IsRootSet R) (hP : P ∈ parabolics R a)
    (hP' : P' ∈ parabolics R a) (L : Submodule ℝ E) (f : E → PartialL)
    (x : E) (Λ : StrongDual ℝ a) :
    cM (subsystem R L) a (family a (P ∩ subsystem R L) (partialRatios f) x) Λ =
      cM (subsystem R L) a
        (family a (P' ∩ subsystem R L) (partialRatios (reorient P f)) x) Λ := by
  rw [family_reflect, family_reflect]
  refine Finset.sum_congr rfl fun Q hQ => congrArg (· * _) ?_
  have ht (β : E) : coord a x (-β) = -coord a x β := by
    simp [coord, restrictedRoot, inner_neg_left]
  have hu (β : E) : coord a x (-β) + Λ (restrictedRoot a (-β)) / 2 =
      -(coord a x β + Λ (restrictedRoot a β) / 2) := by
    rw [ht, restrictedRoot, map_neg, map_neg, neg_div, neg_add]
    rfl
  simp only [halfShift, ratio, value_reorient hR hP hP' hQ f ht,
    value_reorient hR hP hP' hQ f (t := fun β => coord a x β + Λ (restrictedRoot a β) / 2) hu]

variable [MeasurableSpace E] [BorelSpace E]

theorem coefficient_reorient (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hP' : P' ∈ parabolics R a) (hL : L ∈ leviSpaces R a)
    {f : E → PartialL} (hf : ∀ β ∈ P, (f β).FiniteOrder) :
    partialCoefficient R a P f L = partialCoefficient R a P' (reorient P f) L := by
  let g := reorient P f
  have hg := finiteOrder_reorient hR hP hP' hf
  have hd (β : E) (_ : β ∈ R) : IsOpen (jointDomain f g β) ∧ Dense (jointDomain f g β) :=
    ⟨(f β).open_domain.inter (g β).open_domain,
      (f β).dense_domain.inter_of_isOpen_left (g β).dense_domain (f β).open_domain⟩
  have he : Set.EqOn (partialCoefficient R a P f L) (partialCoefficient R a P' g L)
      (regularSet R a (jointDomain f g) L) := by
    intro x hx
    have ht := partial_limit hR ha hP hf hL (x := x) (fun β hβ hn hv => (hx β hβ hn hv).1)
    simp only [cM_reorient hR hP hP' L f] at ht
    exact tendsto_nhds_unique ht (partial_limit hR ha hP' hg hL
      (fun β hβ hn hv => (hx β hβ hn hv).2))
  exact funext fun x => he.closure (extends_partial hR ha hP hf L hL).1.1.continuous
    (extends_partial hR ha hP' hg L hL).1.1.continuous (dense_regularSet hd a L x)

end Chamber
end Langlands.TraceFormula.Ordinary.OutsideRatios
