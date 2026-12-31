import Langlands.Global.LeftCosetFundamentalDomain
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Rational periodization of a fibre mass -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

variable {K B H : Type*} [Group K] [Group B] [Group H]

/-- Enumerate the rational subgroup by its image and the rational kernel. -/
private theorem rational_bijective
    (j : K →* B) (p : B →* H) (Δ : Subgroup K) (Γ : Subgroup B)
    (hj : Function.Injective j) (hex : Δ.map j = Γ ⊓ p.ker)
    (r : Γ.map p → B) (hr : ∀ q, r q ∈ Γ) (hpr : ∀ q, p (r q) = q) :
    ∃ e : (Γ.map p × Δ) ≃ Γ, ∀ q l, (e (q, l) : B) = j l * r q := by
  have hjl (l : Δ) : j l ∈ Γ ⊓ p.ker := by rw [← hex]; exact ⟨l, l.property, rfl⟩
  let v : (Γ.map p × Δ) → Γ := fun z => ⟨j z.2 * r z.1, Γ.mul_mem (hjl z.2).1 (hr _)⟩
  refine ⟨Equiv.ofBijective v ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · rintro ⟨q, l⟩ ⟨q', l'⟩ hv
    have h : j l * r q = j l' * r q' := congrArg Subtype.val hv
    have he := congrArg p h
    rw [map_mul, map_mul, hpr, hpr, MonoidHom.mem_ker.mp (hjl l).2,
      MonoidHom.mem_ker.mp (hjl l').2, one_mul, one_mul] at he
    obtain rfl : q = q' := Subtype.ext he
    obtain rfl : l = l' := Subtype.ext (hj (mul_right_cancel h))
    rfl
  · intro b
    let q : Γ.map p := ⟨p b, b, b.property, rfl⟩
    have hm : (b : B) * (r q)⁻¹ ∈ Δ.map j := by
      rw [hex]
      refine ⟨Γ.mul_mem b.property (Γ.inv_mem (hr _)), ?_⟩
      change p ((b : B) * (r q)⁻¹) = 1
      rw [map_mul, map_inv, hpr]
      exact mul_inv_cancel _
    obtain ⟨l, hl, he⟩ := hm
    exact ⟨(q, ⟨l, hl⟩), Subtype.ext (show j l * r q = b by rw [he, inv_mul_cancel_right])⟩

/-- Integrating over the kernel and summing over the rational image unfolds to
one integral on a kernel fundamental domain. -/
theorem periodize_image [MeasurableSpace K] [MeasurableMul K]
    [MeasurableSpace B] [MeasurableMul B]
    (j : K →* B) (p : B →* H) (Δ : Subgroup K) (Γ : Subgroup B)
    [Countable Δ] [Countable Γ] (κ : Measure K) [κ.IsMulLeftInvariant]
    (hj : Function.Injective j) (hjm : Measurable j) (hex : Δ.map j = Γ ⊓ p.ker)
    (hc : ∀ t b, j t * b = b * j t)
    {S : Set K} (hS : IsFundamentalDomain Δ S κ)
    {T Y : Set B} (hT : ∀ b : B, ∃! γ : Γ, (γ : B) * b ∈ T)
    (hs : MeasurableSet (T ∩ Y)) (hY : ∀ (γ : Γ) b, (γ : B) * b ∈ Y ↔ b ∈ Y)
    (a : H → ℝ≥0∞) (ha : ∀ b, a (p b) = κ ((fun t => j t * b) ⁻¹' (T ∩ Y))) (b : B) :
    (∑' q : Γ.map p, a (q * p b)) = ∫⁻ t in S, Y.indicator (1 : B → ℝ≥0∞) (j t * b) ∂κ := by
  classical
  have hr (q : Γ.map p) : ∃ r, r ∈ Γ ∧ p r = q := q.property
  choose r hr hpr using hr
  obtain ⟨e, he⟩ := rational_bijective j p Δ Γ hj hex r hr hpr
  let f := (T ∩ Y).indicator (1 : B → ℝ≥0∞)
  let u := fun (z : Γ.map p × Δ) (t : K) => f ((e z : B) * (j t * b))
  have : Countable (Γ.map p × Δ) := e.injective.countable
  have hu (z : Γ.map p × Δ) : Measurable (u z) :=
    (measurable_one.indicator hs).comp ((hjm.mul_const b).const_mul _)
  calc
    _ = ∑' z : Γ.map p × Δ, ∫⁻ t in S, u z t ∂κ := by
      rw [ENNReal.tsum_prod']
      refine tsum_congr fun q => ?_
      rw [← hpr q, ← map_mul, ha, ← lintegral_indicator_one (hjm.mul_const _ hs),
        hS.lintegral_eq_tsum'']
      refine tsum_congr fun l => lintegral_congr fun t => ?_
      change ((fun t => j t * (r q * b)) ⁻¹' (T ∩ Y)).indicator 1 ((l : K) * t) =
        f ((e (q,l) : B) * (j t * b))
      rw [he, ← indicator_comp_right]
      change f (j ((l : K) * t) * (r q * b)) = _
      rw [map_mul, mul_assoc, ← mul_assoc (j t), hc t (r q), mul_assoc, mul_assoc]
    _ = ∫⁻ t in S, ∑' z, u z t ∂κ := (lintegral_tsum fun z => (hu z).aemeasurable).symm
    _ = _ := by
      refine lintegral_congr fun t => ?_
      let y := j t * b
      change (∑' z, f ((e z : B) * y)) = Y.indicator 1 y
      rw [e.tsum_eq (fun γ : Γ => f ((γ : B) * y))]
      obtain ⟨γ, hγ, huniq⟩ := hT y
      rw [tsum_eq_single γ (fun δ hδ => indicator_of_notMem
        (fun hm => hδ (huniq δ hm.1)) _)]
      by_cases hy : y ∈ Y
      · exact (indicator_of_mem (show (γ : B) * y ∈ T ∩ Y from
          ⟨hγ, (hY _ _).mpr hy⟩) _).trans (indicator_of_mem hy (1 : B → ℝ≥0∞)).symm
      · exact (indicator_of_notMem (show (γ : B) * y ∉ T ∩ Y from
          fun hm => hy ((hY _ _).mp hm.2)) _).trans (indicator_of_notMem hy _).symm

private theorem tsum_index (M : Subgroup H) (hi : M.index ≠ 0) (f : H → ℝ≥0∞)
    (c : ℝ≥0∞) (hf : ∀ h, (∑' m : M, f (m * h)) = c) :
    (∑' h, f h) = M.index * c := by
  have : Finite (H ⧸ M) := Subgroup.index_ne_zero_iff_finite.mp hi
  let _ := Fintype.ofFinite (H ⧸ M)
  let r : ((H ⧸ M) × M) → H := fun z => z.1.out * z.2
  have hr (z) : (r z : H ⧸ M) = z.1 :=
    (QuotientGroup.mk_mul_of_mem z.1.out z.2.property).trans (QuotientGroup.out_eq' _)
  have hrb : Function.Bijective r := by
    constructor
    · rintro ⟨q, m⟩ ⟨q', m'⟩ he
      have hq : q = q' := (hr (q, m)).symm.trans
        ((congrArg (fun h : H => (h : H ⧸ M)) he).trans (hr (q', m')))
      subst q'
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro h
      let q : H ⧸ M := h
      exact ⟨(q, ⟨q.out⁻¹ * h, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩),
        mul_inv_cancel_left q.out h⟩
  let e := (Equiv.ofBijective r hrb).trans (Equiv.inv H)
  calc
    _ = ∑' z, f (e z) := (e.tsum_eq f).symm
    _ = ∑' _q : H ⧸ M, c := by
      rw [ENNReal.tsum_prod']
      refine tsum_congr fun q => ?_
      rw [← hf q.out⁻¹, ← (Equiv.inv M).tsum_eq (fun m : M => f (m * q.out⁻¹))]
      refine tsum_congr fun m => ?_
      change f (q.out * (m : H))⁻¹ = f ((m : H)⁻¹ * q.out⁻¹)
      rw [mul_inv_rev]
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Subgroup.index, Nat.card_eq_fintype_card]

private theorem tsum_relIndex (M Λ : Subgroup H) (hle : M ≤ Λ)
    (hi : M.relIndex Λ ≠ 0) (f : H → ℝ≥0∞)
    (c : ℝ≥0∞) (hf : ∀ h ∈ Λ, (∑' m : M, f (m * h)) = c) :
    (∑' h : Λ, f h) = M.relIndex Λ * c := by
  refine tsum_index (M.subgroupOf Λ) hi (fun h => f h) c fun h => ?_
  rw [← hf h h.property]
  exact (Subgroup.subgroupOfEquivOfLe hle).toEquiv.tsum_eq (fun m : M => f (m * h))

/-- The periodization by all rational points vanishes away from the rational
saturation of the image. On that saturation it counts the relative index. -/
theorem periodize_target (Γ P M : Subgroup H) [P.Normal] (hle : M ≤ Γ ⊓ P)
    (hi : M.relIndex (Γ ⊓ P) ≠ 0) (a w : H → ℝ≥0∞)
    (hoff : ∀ h, h ∉ P → a h = 0) (hw : ∀ (γ : Γ) h, w (γ * h) = w h)
    (ha : ∀ h ∈ P, (∑' m : M, a (m * h)) = w h) (h : H) :
    (∑' γ : Γ, a (γ * h)) =
      (↑(Γ ⊔ P) : Set H).indicator (fun x => M.relIndex (Γ ⊓ P) * w x) h := by
  classical
  by_cases hh : h ∈ Γ ⊔ P
  · rw [indicator_of_mem hh]
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hh
    rw [hw ⟨y, hy⟩]
    let ι : (Γ ⊓ P : Subgroup H) → Γ := fun l => ⟨l, l.property.1⟩
    have hinj : Function.Injective ι := fun _ _ he => Subtype.ext (congrArg Γ.subtype he)
    calc
      _ = ∑' γ : Γ, a (γ * z) := by
        rw [← (Equiv.mulRight (⟨y, hy⟩ : Γ)).tsum_eq (fun γ : Γ => a (γ * z))]
        exact tsum_congr fun γ => congrArg a (mul_assoc _ _ _).symm
      _ = ∑' l : (Γ ⊓ P : Subgroup H), a (l * z) := by
        refine (hinj.tsum_eq (f := fun γ : Γ => a (γ * z)) ?_).symm
        intro γ hγ
        refine ⟨⟨γ, γ.property, ?_⟩, rfl⟩
        by_contra hn
        exact hγ (hoff _ fun hm => hn ((P.mul_mem_cancel_right hz).mp hm))
      _ = _ := by
        refine tsum_relIndex M _ hle hi (fun x => a (x * z)) (w z) ?_
        intro x hx
        simp_rw [mul_assoc]
        exact (ha _ (P.mul_mem hx.2 hz)).trans (hw ⟨x, hx.1⟩ z)
  · rw [indicator_of_notMem hh]
    refine (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) fun γ => hoff _ fun hm => hh ?_).trans
      tsum_zero
    have hg : (γ : H) ∈ Γ ⊔ P := (show Γ ≤ Γ ⊔ P from le_sup_left) γ.property
    exact ((Γ ⊔ P).mul_mem_cancel_left hg).mp ((show P ≤ Γ ⊔ P from le_sup_right) hm)

/-- Summing over representatives preserving the strip recovers its full mass.
The factor on the left counts the translates of the original integral. -/
theorem integral_periodize [MeasurableSpace H] [MeasurableMul H]
    (Γ U : Subgroup H) [Countable Γ] (hi : U.index ≠ 0)
    (ν : Measure H) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    {T W : Set H} (hT : IsFundamentalDomain Γ T ν) (hW : MeasurableSet W)
    (hr : ∀ q : H ⧸ U, ∃ r : H, (r : H ⧸ U) = q ∧ ∀ h, h * r ∈ W ↔ h ∈ W)
    (a : H → ℝ≥0∞) (ha : Measurable a) (c : ℝ≥0∞)
    (hp : ∀ h, (∑' γ : Γ, a (γ * h)) =
      (U : Set H).indicator (fun x => c * W.indicator 1 x) h) :
    U.index * (∫⁻ h, a h ∂ν) = c * ν (T ∩ W) := by
  classical
  have : Finite (H ⧸ U) := Subgroup.index_ne_zero_iff_finite.mp hi
  let _ := Fintype.ofFinite (H ⧸ U)
  choose r hq hwr using hr
  have hm (q : H ⧸ U) (γ : Γ) : Measurable (fun h : H => a ((γ * h) * r q)) :=
    ha.comp ((measurable_id.const_mul _).mul_const _)
  calc
    _ = ∑' _q : H ⧸ U, ∫⁻ h, a h ∂ν := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.index,
        Nat.card_eq_fintype_card]
    _ = ∑' q : H ⧸ U, ∫⁻ h in T, ∑' γ : Γ, a ((γ * h) * r q) ∂ν := by
      refine tsum_congr fun q => ?_
      rw [← lintegral_mul_right_eq_self a (r q),
        hT.lintegral_eq_tsum'' (fun h => a (h * r q)), lintegral_tsum
          (fun γ => (hm q γ).aemeasurable)]
      rfl
    _ = ∫⁻ h in T, ∑' q : H ⧸ U, ∑' γ : Γ, a ((γ * h) * r q) ∂ν :=
      (lintegral_tsum fun q => (Measurable.tsum (hm q)).aemeasurable).symm
    _ = ∫⁻ h in T, c * W.indicator 1 h ∂ν := by
      refine lintegral_congr fun h => ?_
      have he (q : H ⧸ U) : h * r q ∈ U ↔ ((h⁻¹ : H) : H ⧸ U) = q := by
        exact (show h * r q ∈ U ↔ ((h⁻¹ : H) : H ⧸ U) = r q by
          rw [QuotientGroup.eq, inv_inv]).trans (by rw [hq])
      simp_rw [mul_assoc, hp]
      rw [tsum_eq_single ((h⁻¹ : H) : H ⧸ U) (fun q hn => indicator_of_notMem
        (fun hh => hn ((he q).mp hh).symm) _), indicator_of_mem ((he _).mpr rfl)]
      by_cases hh : h ∈ W
      · rw [indicator_of_mem ((hwr _ _).mpr hh), indicator_of_mem hh]; rfl
      · rw [indicator_of_notMem (mt (hwr _ _).mp hh), indicator_of_notMem hh]
    _ = _ := by
      rw [lintegral_const_mul c (measurable_one.indicator hW), setLIntegral_indicator hW,
        inter_comm]
      exact congrArg (c * ·) (setLIntegral_one _)

end Langlands.Stabilization.TwistedElliptic.CentralSequence
