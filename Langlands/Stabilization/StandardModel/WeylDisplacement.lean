import Langlands.Stabilization.StandardModel.RootParity
import Langlands.Stabilization.StandardModel.WeylTorusSum
import Langlands.Stabilization.StandardModel.TorusLattice

/-! The displacement of a torus point by a normalizer representative. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.WeylDisplacement

open Endoscopy.Parameter Coefficient RootParity WeylTorusSum TorusLattice

variable {n : ℕ} {G : Subgroup (ComplexGL n)}

def point (P : BasedTorus G) : Points P.chart.rank →* ComplexGL n :=
  P.T.subtype.comp P.chart.coord.toMonoidHom

theorem injective (P : BasedTorus G) : Function.Injective (point P) :=
  fun _ _ h => P.chart.coord.injective (Subtype.ext h)

theorem covers (P : BasedTorus G) {t} (ht : t ∈ P.T) : ∃ z, point P z = t := by
  obtain ⟨z,hz⟩ := P.chart.coord.surjective ⟨t,ht⟩
  exact ⟨z,congrArg Subtype.val hz⟩

variable (D : WeylFibre G G) (w : D.W)

def Move (z v : Points D.base.chart.rank) : Prop :=
  D.rep w * point D.base (v*z) = point D.base z * D.rep w

theorem move (z v) : Move D w z v ↔
    ∀ a, evaluate z ((D.action w - 1).mulVec a) = evaluate v a := by
  obtain ⟨u,hu⟩ := WeylCoordinates.acts D w z
  have he (a) : evaluate z ((D.action w).mulVec a) = evaluate u a := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [evaluate_val,evaluate_val]
    exact D.induced w a z u hu
  change D.rep w * point D.base u = point D.base z * D.rep w at hu
  rw [Move,← hu,mul_right_inj,(injective D.base).eq_iff,← evaluate_injective.eq_iff,
    DFunLike.ext_iff]
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,map_sub,he,evaluate_mul,sub_eq_iff_eq_add]
  exact forall_congr' fun _ => eq_comm

theorem full (hd : (D.action w - 1).det ≠ 0) (v) : ∃ z, Move D w z v := by
  obtain ⟨z,hz⟩ := image_full hd v
  exact ⟨z,(move D w _ _).mpr hz⟩

theorem mem (z) : point D.base z ∈ fixed D w ↔ Move D w z 1 := by
  rw [fixed,Subgroup.mem_inf,and_iff_right (show point D.base z ∈ D.base.T from
    (D.base.chart.coord z).property),Subgroup.mem_centralizer_singleton_iff,Move,one_mul,eq_comm]

theorem order (hd : (D.action w - 1).det ≠ 0) :
    Nat.card (fixed D w) = (D.action w - 1).det.natAbs := by
  have h (z) : point D.base z ∈ fixed D w ↔ ∀ a, evaluate z ((D.action w - 1).mulVec a) = 0 := by
    rw [mem,move]
    simp [evaluate]
  let f (z : Kernel (D.action w - 1)) : fixed D w := ⟨point D.base z.val,(h _).mpr z.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ he => Subtype.ext (injective D.base
      (congrArg (fun x : fixed D w => x.val) he)),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := covers D.base hx.1
    exact ⟨⟨z,(h z).mp hx⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (kernel_card hd)

variable {D w} {z v y u : Points D.base.chart.rank}

theorem Move.mul (h : Move D w z v) (k : Move D w y u) : Move D w (z*y) (v*u) := by
  unfold Move at *
  rw [mul_mul_mul_comm v u z y,map_mul,map_mul (point D.base) z y,← mul_assoc,h,
    mul_assoc,k,mul_assoc]

theorem Move.square (h : Move D w z v) : Move D w (z^2) (v^2) := by
  rw [sq,sq]
  exact h.mul h

theorem Move.fixed (h : Move D w z v) (hv : v^2 = 1) : point D.base (z^2) ∈ fixed D w :=
  (mem D w _).mpr (hv ▸ h.square)

theorem lift (t : fixed D w) : ∃ z v, point D.base (z^2) = t.val ∧ Move D w z v ∧ v^2 = 1 := by
  obtain ⟨y,hy⟩ := covers D.base t.property.1
  choose z hz using fun i => zpow_surjective (show (2 : ℤ) ≠ 0 by decide) (y i)
  have he : z^2 = y := by ext i : 1; simpa using hz i
  rw [← he] at hy
  obtain ⟨u,hu⟩ := WeylCoordinates.acts D w z
  have hm : Move D w z (u / z) := by rw [Move,div_mul_cancel]; exact hu
  refine ⟨z,u/z,hy,hm,?_⟩
  have h := (mem D w _).mp (hy.symm ▸ t.property)
  have hh := hm.square
  unfold Move at hh h
  rw [one_mul] at h
  exact mul_right_cancel ((injective D.base (mul_left_cancel (hh.trans h.symm))).trans
    (one_mul _).symm)

def even (P : BasedTorus G) : Prop := ∀ v, v^2 = 1 → parity P v = 1

def signAt (D : WeylFibre G G) (w : D.W) (t : fixed D w) : ℂ :=
  (rootSign (roots D.base t.val) (D.action w) : ℂ)

theorem Move.sign (ha : Algebraic G) (h : Move D w z v) (hv : v^2 = 1)
    (t : WeylTorusSum.fixed D w) (ht : point D.base (z^2) = t.val) :
    signAt D w t = (rootSign D.base.positive (D.action w) : ℂ) * parity D.base v := by
  have he : roots D.base t.val =
      D.base.positive.filter (fun a => torusCharacter a (z^2) = 1) := by
    rw [← ht]
    exact WeylRestriction.positive ha D.base (z^2)
  rw [signAt,he]
  exact RootParity.weyl D w z v hv h

theorem translate (ha : Algebraic G) (h : Move D w z v) (hv : v^2 = 1)
    (t : fixed D w) :
    signAt D w (⟨_,h.fixed hv⟩ * t) = parity D.base v * signAt D w t := by
  obtain ⟨y,u,hy,hm,hu⟩ := lift t
  rw [hm.sign ha hu t hy,(h.mul hm).sign ha (by rw [mul_pow,hv,hu,mul_one]) _
    (by rw [mul_pow,map_mul,hy]; rfl),map_mul]
  ring

theorem vanish (ha : Algebraic G) (hd : (D.action w - 1).det ≠ 0)
    (ho : ¬even D.base) [Fintype (fixed D w)] :
    ∑ t, signAt D w t = 0 := by
  unfold even at ho
  push Not at ho
  obtain ⟨v,hv,hne⟩ := ho
  obtain ⟨z,hz⟩ := full D w hd v
  let x : fixed D w := ⟨_,hz.fixed hv⟩
  have he : parity D.base v * (∑ t, signAt D w t) = ∑ t, signAt D w t := by
    rw [Finset.mul_sum,← Equiv.sum_comp (Equiv.mulLeft x) (signAt D w)]
    exact Finset.sum_congr rfl fun t _ => (translate ha hz hv t).symm
  by_contra h
  exact hne ((mul_eq_right₀ h).mp he)

theorem value (ha : Algebraic G) (D : WeylFibre G G) (w : D.W) :
    fixedWeight D w = if (D.action w - 1).det ≠ 0 ∧ even D.base then
        (rootSign D.base.positive (D.action w) : ℝ) else 0 := by
  rw [fixedWeight]
  split
  next hd =>
    let _ : Finite (fixed D w) := InfiniteCenter.fixed_finite D w hd
    let _ := Fintype.ofFinite (fixed D w)
    apply Complex.ofReal_injective
    push_cast
    by_cases he : even D.base
    · rw [ite_eq_left ⟨hd,he⟩,Complex.ofReal_ratCast]
      have hc (t : fixed D w) : signAt D w t = (rootSign D.base.positive (D.action w) : ℂ) := by
        obtain ⟨z,v,hz,hm,hv⟩ := lift t
        rw [hm.sign ha hv t hz,he v hv,mul_one]
      change (∑ t, signAt D w t) * ((D.action w - 1).det.natAbs : ℂ)⁻¹ = _
      simp_rw [hc]
      rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,order D w hd,nsmul_eq_mul,
        mul_comm ((D.action w - 1).det.natAbs : ℂ),mul_assoc,mul_inv_cancel₀, mul_one]
      exact_mod_cast Int.natAbs_ne_zero.mpr hd
    · rw [ite_eq_right (fun h => he h.2),Complex.ofReal_zero]
      change (∑ t, signAt D w t) * ((D.action w - 1).det.natAbs : ℂ)⁻¹ = _
      rw [vanish ha hd he,zero_mul]
  next hd => simp [hd]

open CommutingPair WeylRestriction

def regularAverage (D : WeylFibre G G) (r : ComplexGL n) : ℝ :=
  let _ := D.finite
  (count D (neutral G) : ℝ)⁻¹ * ∑ w ∈ Finset.univ with
    D.rep w ∈ Component G r ∧ (D.action w - 1).det ≠ 0,
    (rootSign D.base.positive (D.action w) : ℝ)

theorem connected_sum (hr : Reductive G) {r : ComplexGL n} (hg : r ∈ G)
    (D : WeylFibre G G) {R} (hR : Reps G 1 R) :
    WeylExchange.sum G r R = if even D.base then regularAverage D r else 0 := by
  let _ := D.finite
  rw [fixed_sum hr hg D hR]
  by_cases he : even D.base
  · rw [ite_eq_left he,regularAverage]
    simp only [value hr.1,he,and_true,← Finset.sum_filter,Finset.filter_filter]
  · simp [value hr.1,he]

end Langlands.Stabilization.StandardModel.WeylDisplacement
