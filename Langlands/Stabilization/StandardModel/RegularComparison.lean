import Langlands.Stabilization.StandardModel.SliceTrace

/-! Reduction to two signed averages over regular elements. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularComparison

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair InnerComponent

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s r : ComplexGL n}

def connected (D : WeylFibre G G) (r : ComplexGL n) : ℝ :=
  if WeylDisplacement.even D.base then WeylDisplacement.regularAverage D r else 0

def twisted (hf : IsOfFinOrder s) (P : BasedTorus (cent G s))
    (D : WeylFibre (SliceNormalizer.group G s P.T) (SliceNormalizer.group G s P.T))
    (hD : D.base.T = P.T) : ℝ :=
  if SliceSpectrum.even G D.base s hf then SliceNormalizer.regularAverage P D hD else 0

def Comparison : Prop :=
  ∀ {m : ℕ} (H : Subgroup (ComplexGL m)), Reductive H →
    ¬Nonempty (TorusChart (neutral H)) → ∀ g ∈ H,
    (∀ z ∈ Component H g, ¬Commutes H z) → Finite (FixedCenter.fixed H g) →
    (∃ x ∈ Component H g, IsOfFinOrder x) →
    ∃ (s : ComplexGL m) (_ : s ∈ Component H g) (hf : IsOfFinOrder s)
      (P : BasedTorus (cent H s))
      (D : WeylFibre (SliceNormalizer.group H s P.T) (SliceNormalizer.group H s P.T))
      (hD : D.base.T = P.T) (E : WeylFibre H H), twisted hf P D hD = connected E g

theorem torsion (hr : Reductive G) (D : WeylFibre G G) (w : D.W)
    (hd : (D.action w - 1).det ≠ 0) : IsOfFinOrder (D.rep w) := by
  let _ := TorusNormalizer.finite hr.1 D.base.chart
    (MaximalTorus.centralizer hr D.base.chart D.base.le D.base.maximal)
  let k := (Nat.card (NormalizerEnumeration.classes G D.base.T)).factorial
  have hm : D.rep w ^ k ∈ WeylTorusSum.fixed D w :=
    ⟨NormalizerEnumeration.power_mem (D.rep w) (D.mem w).1 (D.mem w).2,
      Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl _).pow_left _ )⟩
  let _ : Finite (WeylTorusSum.fixed D w) := InfiniteCenter.fixed_finite D w hd
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k * Nat.card (WeylTorusSum.fixed D w),
    Nat.mul_pos (Nat.factorial_pos _) Nat.card_pos,?_⟩
  rw [pow_mul]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_,hm⟩ : WeylTorusSum.fixed D w)))

theorem empty (hr : Reductive G) (h : ¬∃ x ∈ Component G r, IsOfFinOrder x)
    (D : WeylFibre G G) : connected D r = 0 := by
  let _ := D.finite
  have he : (Finset.univ.filter (fun w => D.rep w ∈ Component G r ∧
      (D.action w - 1).det ≠ 0)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨_,hr',hd⟩ := Finset.mem_filter.mp hw
    exact h ⟨_,hr',torsion hr D w hd⟩
  simp [connected,WeylDisplacement.regularAverage,he]

theorem exchange (h : Comparison) : WeylExchange.Exchange := by
  intro m H hr hn g hg ho hf R T hR hT
  by_cases hs : ∃ x ∈ Component H g, IsOfFinOrder x
  · obtain ⟨s,hs,hf',P,D,hD,E,he⟩ := h H hr hn g hg ho hf hs
    have hR' : Reps H s R := by
      unfold Reps
      rw [SigmaUnionReduction.same.mpr hs]
      exact hR
    rw [SliceNormalizer.twisted_sum P D hD hr (mem_group hg hs) hf' hR',
      WeylDisplacement.connected_sum hr hg E hT]
    exact he
  · have he : R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hm,ht⟩ := hR.1 x hx
      exact hs ⟨x,hm,CommutingPair.torsion (mem_group hg hm) ht⟩
    obtain ⟨E⟩ := MaximalTorus.exists_weyl hr
    rw [he,WeylDisplacement.connected_sum hr hg E hT]
    exact (show WeylExchange.sum H 1 ∅ = 0 by simp [WeylExchange.sum]).trans (empty hr hs E).symm

theorem reduce (t : TorusComparisonStatement) (h : Comparison) : SigmaStatement :=
  WeylExchange.reduce t (exchange h)

end Langlands.Stabilization.StandardModel.RegularComparison
