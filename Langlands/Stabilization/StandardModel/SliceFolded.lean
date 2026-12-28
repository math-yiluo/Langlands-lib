import Langlands.Stabilization.StandardModel.ChartComponent

/-! # Regularity on the fixed lattice and the slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair SliceNormalizer WeylCoordinates
open WeylDisplacement (point covers)
open RootOrientations (Lattice)
open ChartWeyl (Data FixedRegular)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s t : ComplexGL n}
  (B : BasedTorus A) (Q : BasedTorus G) (hl : B.T ≤ Q.T)

theorem restriction_commutes (K : Change Q.chart Q.chart t) (H : Change B.chart B.chart t)
    (a : Lattice Q) : restriction B Q hl (K.lattice a) = H.lattice (restriction B Q hl a) := by
  apply character_inj
  intro y
  obtain ⟨z,rfl⟩ := H.points.surjective y
  have he : embedding B Q hl (H.points z) = K.points (embedding B Q hl z) := by
    apply WeylDisplacement.injective Q
    rw [embed_point,show ∀ u, point Q (K.points u) = t * point Q u * t⁻¹ from K.conjugate,
      embed_point]
    exact H.conjugate z
  rw [restrict_eval,he,K.pairing,H.pairing,restrict_eval]

variable (P : BasedTorus (cent G s)) (hB : B.T = P.T) (hr : Reductive G) (hs : s ∈ G)
  (hf : IsOfFinOrder s) (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (F : Change Q.chart Q.chart s)

include hl hB hr hs hf hn in
theorem regular_iff (K : Change Q.chart Q.chart t) (H : Change B.chart B.chart t)
    (h : Commute K.lattice F.lattice) :
    FixedRegular (Q := Q) F.lattice K.lattice ↔ ChartWeyl.Regular (Q := B) H.lattice := by
  let r := restriction B Q hl
  have he := restriction_commutes B Q hl K H
  constructor
  · intro hw a ha
    obtain ⟨k,hk,v,hv⟩ := norm_lift B Q hl P hB F hf
    have hv' : F.lattice (K.lattice (v a)) = K.lattice (v a) := by
      change (F.lattice * K.lattice) (v a) = _
      rw [← h.eq,LinearEquiv.mul_apply,(hv a).1]
    have hz : v a = 0 := hw _ (hv a).1 (fixed_inj B Q hl hr hs hf P hB hn F hv' (hv a).1
      (by rw [he,(hv a).2,map_nsmul,ha]))
    apply nsmul_right_injective hk.ne'
    change k • a = k • (0 : Lattice B)
    rw [← (hv a).2,hz,map_zero,smul_zero]
  · intro hw a ha hka
    have hz : r a = 0 := hw _ (by rw [show r = restriction B Q hl from rfl,← he,hka])
    exact fixed_inj B Q hl hr hs hf P hB hn F ha (map_zero _) (hz.trans (map_zero _).symm)

variable (U : Data Q) (D : WeylFibre (group G s P.T) (group G s P.T)) (hD : D.base.T = P.T)
  (hp : P.T ≤ Q.T)

def Lifts : Prop := ∀ w : U.fixed F.lattice, ∃ b : ChartWeyl.normalizer Q,
  b.val ∈ neutral (cent G s) ∧ b.val ∈ Subgroup.normalizer (P.T : Set _) ∧ U.action b = w.val

def rep (i : D.W) : ChartWeyl.normalizer Q :=
  ⟨D.rep i,inclusion hr hs hf P Q hp (D.mem i).1⟩

def toFixed (i : D.W) : U.fixed F.lattice := by
  let x := rep Q P hr hs hf D hp i
  refine ⟨U.action x,U.mem x,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  obtain ⟨K⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp x.property.2)
  rw [U.action_eq x K]
  obtain ⟨y,hy,e⟩ := SliceNormalizer.mem (D.mem i).1 (self P.T s)
  exact (ChartWeyl.commute (Q := Q) F K ⟨y,hp hy,e⟩).eq

include hn hD in
theorem regular_rep (i : D.W) :
    FixedRegular (Q := Q) F.lattice (toFixed Q P hr hs hf F U D hp i).val ↔
      (D.action i-1).det ≠ 0 := by
  let x := rep Q P hr hs hf D hp i
  obtain ⟨K⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp x.property.2)
  obtain ⟨H⟩ := change_exists D.base.chart D.base.chart (Subgroup.mem_normalizer_iff.mp (D.mem i).2)
  let w := toFixed Q P hr hs hf F U D hp i
  have he : w.val = K.lattice := U.action_eq x K
  have hc : Commute K.lattice F.lattice := by
    rw [← he]; exact Subgroup.mem_centralizer_singleton_iff.mp w.property.2
  change FixedRegular (Q := Q) F.lattice w.val ↔ _
  rw [he,regular_iff D.base Q (hD.le.trans hp) P hD hr hs hf hn F K H hc]
  exact ChartWeyl.regular_iff _ _ (action_lattice D i H (fun _ _ => rfl))

theorem proportion {I V : Type} [Fintype I] [Group V] [Finite V] (p : I → V)
    (R : V → Prop) (S : I → Prop) (he : ∀ i, R (p i) ↔ S i)
    (h : ∀ v, ∃ σ : Equiv.Perm I, ∀ i, p (σ i) = v * p i) :
    Nat.card {i // S i} * Nat.card V = Nat.card {v // R v} * Nat.card I := by
  let _ := Fintype.ofFinite V
  let f (v : V) : ℕ := if R v then 1 else 0
  have hi (v : V) : ∑ i, f (v * p i) = Nat.card {i // S i} := by
    obtain ⟨σ,hσ⟩ := h v
    rw [show (∑ i, f (v * p i)) = ∑ i, f (p i) from
      Fintype.sum_equiv σ _ _ (fun i => by rw [hσ])]
    simp [f,he,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hv (i : I) : ∑ v, f (v * p i) = Nat.card {v // R v} := by
    rw [show (∑ v, f (v * p i)) = ∑ v, f v from Equiv.sum_comp (Equiv.mulRight (p i)) f]
    simp [f,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have e := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun v i => f (v * p i))
  simp only [hi,hv,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at e
  rwa [mul_comm,mul_comm _ (Nat.card I)]

theorem lift_mem {b : ComplexGL n} (hb : b ∈ neutral (cent G s))
    (hn' : b ∈ Subgroup.normalizer (P.T : Set _)) : b ∈ group G s P.T := by
  have h := neutral_le_self _ hb
  apply of_normalizes h.1 hn' (self P.T s)
  rw [Subgroup.mem_centralizer_singleton_iff.mp h.2,mul_inv_cancel_right]
  exact self P.T s

include hr hs hf hn hD hp in
theorem fixed_count (hL : Lifts Q P F U) :
    Nat.card {i : D.W // (D.action i-1).det ≠ 0} * Nat.card (U.fixed F.lattice) =
    Nat.card {w : U.fixed F.lattice // FixedRegular (Q := Q) F.lattice w.val} * Nat.card D.W := by
  let _ := D.finite
  apply proportion (toFixed Q P hr hs hf F U D hp) _ _ (regular_rep Q P hr hs hf hn F U D hD hp)
  intro w
  obtain ⟨b,hb,hb',he⟩ := hL w
  obtain ⟨σ,hσ⟩ := permute_lifts P D hD (lift_mem P hb hb')
  refine ⟨σ,fun i => Subtype.ext ?_⟩
  change U.action (rep Q P hr hs hf D hp (σ i)) = w.val * U.action (rep Q P hr hs hf D hp i)
  rw [← he,← map_mul,U.action_iff]
  exact hp (hD.le (hσ i))

include hr hs hf hp in
theorem lift_rep (hL : Lifts Q P F U) (i : D.W) :
    ∃ b ∈ group G s P.T, b*s = s*b ∧ D.rep i*b⁻¹ ∈ Q.T ∧ b ∈ neutral (cent G s) := by
  let w := toFixed Q P hr hs hf F U D hp i
  obtain ⟨b,hb,hb',he⟩ := hL w
  have e : b.val⁻¹ * D.rep i ∈ Q.T := (U.action_iff b (rep Q P hr hs hf D hp i)).mp he
  refine ⟨b.val,lift_mem P hb hb',Subgroup.mem_centralizer_singleton_iff.mp
    (neutral_le_self _ hb).2,?_,hb⟩
  simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp b.property.2 _).mp e

include hr hs hf hp hD in
theorem slice_sign (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hW : MatrixWeylStatement) (hL : Lifts Q P F U) (i : D.W) (hd : (D.action i-1).det ≠ 0) :
    (rootSign (roots G D s) (D.action i) : ℝ) = (-1 : ℝ)^D.base.chart.rank := by
  obtain ⟨b,hb,_,hx,hc⟩ := lift_rep Q P hr hs hf F U D hp hL i
  let C := centralBase P D hD (self P.T s)
  obtain ⟨V⟩ := ChartWeyl.exists_data hm hw hW (red hr hs hf) C
  have hn' : b ∈ Subgroup.normalizer (D.base.T : Set _) := by rw [hD]; exact hb.2.1
  let y : ChartWeyl.normalizer C := ⟨b,hc,hn'⟩
  obtain ⟨H⟩ := change_exists C.chart C.chart (Subgroup.mem_normalizer_iff.mp hn')
  have e : ∀ a, V.action y a = (D.action i).mulVec a := by
    rw [V.action_eq y H]
    exact action_lattice D i H (same_action P Q D hD hp hx hb (by simp))
  exact_mod_cast V.regular_sign _ (V.mem y) _ e hd

end Langlands.Stabilization.StandardModel.RegularSlice
