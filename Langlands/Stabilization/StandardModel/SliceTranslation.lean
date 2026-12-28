import Langlands.Stabilization.StandardModel.SliceParityDescent
import Langlands.Stabilization.StandardModel.SliceVariation

/-! # The action of torus translations on the signed terms of a slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair TorsionCoset
  WeylCoordinates SliceNormalizer
open WeylDisplacement (point covers)
open RootParity (Points)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s x b c t u : ComplexGL n}

theorem action_lattice (D : WeylFibre A A) (w : D.W)
    (F : Change D.base.chart D.base.chart b)
    (h : ∀ a ∈ D.base.T, D.rep w*a*(D.rep w)⁻¹ = b*a*b⁻¹)
    (α : Fin D.base.chart.rank → ℤ) : F.lattice α = (D.action w).mulVec α := by
  apply character_inj
  intro y
  obtain ⟨z,rfl⟩ := F.points.surjective y
  rw [D.induced w α _ z (by rw [F.conjugate,← h _ (D.base.chart.coord z).property]; group)]
  exact F.pairing _ _

theorem action_eq (D : WeylFibre A A) (i j : D.W)
    (h : ∀ a ∈ D.base.T, D.rep j*a*(D.rep j)⁻¹ = D.rep i*a*(D.rep i)⁻¹) :
    D.action j = D.action i := by
  obtain ⟨F⟩ := change_exists D.base.chart D.base.chart (Subgroup.mem_normalizer_iff.mp (D.mem i).2)
  apply Matrix.mulVec_injective
  funext α
  exact (action_lattice D j F h α).symm.trans (action_lattice D i F (fun _ _ => rfl) α)

theorem conjugate_mod {a : ComplexGL n} (h : Commute (c⁻¹ * (x*b)) a) :
    c*a*c⁻¹ = x*(b*a*b⁻¹)*x⁻¹ := by
  calc
    _ = c * (a * (c⁻¹ * (x*b))) * (x*b)⁻¹ := by group
    _ = _ := by rw [← h.eq]; group

variable (P : BasedTorus (cent G s)) (Q : BasedTorus G)
  (D : WeylFibre (group G s P.T) (group G s P.T))
  (hD : D.base.T = P.T) (hl : P.T ≤ Q.T)

include hD hl in
theorem same_action (hx : x ∈ Q.T) (hb : b ∈ group G s P.T)
    (h : c⁻¹*(x*b) ∈ D.base.T) :
    ∀ a ∈ D.base.T, c*a*c⁻¹ = b*a*b⁻¹ := by
  intro a ha
  have hm := (Subgroup.mem_normalizer_iff.mp hb.2.1 a).mp (hD.le ha)
  rw [conjugate_mod (commutes D.base.chart h ha),commutes Q.chart hx (hl hm),mul_inv_cancel_right]

include hD hl in
theorem same_translation (hx : x ∈ Q.T) (h : c⁻¹*(x*b) ∈ D.base.T)
    (ht : t ∈ coset s P.T) (hc : b*t = t*b) : c*t*c⁻¹ = t*delta s x := by
  have hm := (neutral_le_self _ (inside P ht (hD.le h))).2
  rw [conjugate_mod (Subgroup.mem_centralizer_singleton_iff.mp hm),hc,mul_inv_cancel_right]
  obtain ⟨a,ha,rfl⟩ := ht
  have hs := Subgroup.mem_centralizer_singleton_iff.mp (neutral_le_self _ (P.le ha)).2
  rw [← hs,← mul_assoc,commutes Q.chart hx (hl ha),mul_assoc a x s,
    mul_assoc a (x*s),mul_assoc a s,mul_delta]

theorem square_displacement {B : BasedTorus A}
    (F : Change B.chart B.chart b) (z : Points B.chart.rank)
    (h : ∀ a ∈ B.T, c*a*c⁻¹ = b*a*b⁻¹)
    (ht : c*t*c⁻¹ = t*delta s x)
    (hu : c*(t*point B (z^2)) = t*point B (z^2)*c) :
    point B (F.points z * z⁻¹) ^ 2 = (delta s x)⁻¹ := by
  have hz : c*point B (z^2)*c⁻¹ = point B (F.points z)^2 := by
    rw [h (point B (z^2)) (B.chart.coord _).property,← map_pow,← map_pow]
    exact (F.conjugate _).symm
  have he : delta s x * point B (F.points z)^2 = point B z ^ 2 := by
    apply mul_left_cancel (a := t)
    rw [← mul_assoc,← ht,← hz,← map_pow]
    calc
      _ = c*(t*point B (z^2))*c⁻¹ := by group
      _ = _ := by rw [hu,mul_inv_cancel_right]
  rw [← map_pow,mul_pow,inv_pow,map_mul,map_inv,map_pow,map_pow,← he,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel,one_mul]

include hD hl in
theorem translate_sign (ha : Algebraic G) (hx : x ∈ Q.T) (hb : b ∈ group G s P.T)
    (ht : t ∈ coset s P.T) (hf : IsOfFinOrder t) (hc : b*t = t*b)
    (j : D.W) (h : (D.rep j)⁻¹*(x*b) ∈ D.base.T)
    (hu : u ∈ coset s P.T) (hu' : IsOfFinOrder u) (hk : D.rep j*u = u*D.rep j) :
    ∃ v, point D.base v ^ 2 = (delta s x)⁻¹ ∧
      (rootSign (roots G D u) (D.action j) : ℂ) =
        (rootSign (roots G D t) (D.action j) : ℂ) * SliceSpectrum.parity G D.base t hf v := by
  have hb' : b ∈ Subgroup.normalizer (D.base.T : Set _) := by rw [hD]; exact hb.2.1
  obtain ⟨F⟩ := change_exists D.base.chart D.base.chart (Subgroup.mem_normalizer_iff.mp hb')
  obtain ⟨E⟩ := change_exists D.base.chart D.base.chart (Subgroup.mem_normalizer_iff.mp (D.mem j).2)
  have hact := same_action P Q D hD hl hx hb h
  rw [← same ht] at hu
  obtain ⟨a,ha',rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := root D.base.chart (show 0 < 2 by decide) (hD.ge ha')
  obtain ⟨z,rfl⟩ := covers D.base hy
  rw [← map_pow] at hu' hk ⊢
  exact ⟨_,square_displacement F z hact (same_translation P Q D hD hl hx h ht hc) hk,
    SliceSpectrum.variation ha (neutral_le_self _ hb.1) hc D F E (D.action j)
      (action_lattice D j F hact) (action_lattice D j E (fun _ _ => rfl)) hf z
      (neutral_le_self _ (show D.rep j ∈ group G s P.T from (D.mem j).1).1) hk hu'⟩

include hD in
theorem regular_sign (ha : Algebraic G) (hs : s ∈ G)
    (i : D.W) (hd : (D.action i - 1).det ≠ 0) :
    ∃ t ∈ coset s P.T, IsOfFinOrder t ∧ D.rep i*t = t*D.rep i ∧
      (signTerm P D hD i : ℂ) = (rootSign (roots G D t) (D.action i) : ℂ) := by
  obtain ⟨ht,hw⟩ := (exists_fixed P D hD i hd).choose_spec
  refine ⟨_,ht,torsion (mem_group hs (component hs P ht)) (relevant P D hD i hd ha ht hw),
    Subgroup.mem_centralizer_singleton_iff.mp hw.2,?_⟩
  rw [signTerm,dite_eq_left hd,Complex.ofReal_ratCast]

include hD in
theorem parity_on_slice (hf : IsOfFinOrder s) (ht : t ∈ coset s P.T) (hf' : IsOfFinOrder t) :
    SliceSpectrum.parity G D.base t hf' = SliceSpectrum.parity G D.base s hf := by
  obtain ⟨a,ha,rfl⟩ := ht
  obtain ⟨z,rfl⟩ := covers D.base (hD.ge ha)
  exact SliceSpectrum.shift_parity G D.base hf z hf'

include hD hl in
theorem translate_term (ha : Algebraic G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (he : SliceSpectrum.even G D.base s hf) (hx : x ∈ Q.T)
    (v : Points D.base.chart.rank) (hv : point D.base v ^ 2 = (delta s x)⁻¹)
    (i j : D.W) (h : (D.rep j)⁻¹*(x*D.rep i) ∈ D.base.T) :
    (signTerm P D hD j : ℂ) =
      (signTerm P D hD i : ℂ) * SliceSpectrum.parity G D.base s hf v := by
  have hM := action_eq D i j (same_action P Q D hD hl hx (D.mem i).1 h)
  by_cases hd : (D.action i - 1).det ≠ 0
  · obtain ⟨t,ht,hf',hc,hi⟩ := regular_sign P D hD ha hs i hd
    obtain ⟨u,hu,hu',hk,hj⟩ := regular_sign P D hD ha hs j (by rwa [hM])
    obtain ⟨w,hw,e⟩ := translate_sign P Q D hD hl ha hx (D.mem i).1 ht hf' hc j h hu hu' hk
    rw [hj,e,parity_on_slice P D hD hf ht hf',parity_equal he (hw.trans hv.symm),hi,hM]
  · have hd' : ¬(D.action j - 1).det ≠ 0 := by rwa [hM]
    rw [signTerm,signTerm,dite_eq_right hd',dite_eq_right hd]
    simp

include hD in
theorem permute_lifts (hx : x ∈ group G s P.T) :
    ∃ f : Equiv.Perm D.W, ∀ i, (D.rep (f i))⁻¹*(x*D.rep i) ∈ D.base.T := by
  let _ := D.finite
  have hn : x ∈ Subgroup.normalizer (D.base.T : Set _) := by rw [hD]; exact hx.2.1
  choose f h using fun i => (D.complete _ ((group G s P.T).mul_mem hx (D.mem i).1)
    (Subgroup.mul_mem _ hn (D.mem i).2)).exists
  have hi : Function.Injective f := by
    intro i j e
    have h' := h i
    rw [e] at h'
    have hm : (D.rep i)⁻¹ * D.rep j ∈ D.base.T := by
      simpa [mul_assoc] using D.base.T.mul_mem (D.base.T.inv_mem h') (h j)
    exact (D.complete _ (D.mem j).1 (D.mem j).2).unique hm (by simp)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),h⟩

include hD hl in
theorem cancellation (ha : Algebraic G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (he : SliceSpectrum.even G D.base s hf) (hx : x ∈ Q.T)
    (v : Points D.base.chart.rank) (hv : point D.base v ^ 2 = (delta s x)⁻¹)
    (hv' : SliceSpectrum.parity G D.base s hf v ≠ 1) :
    regularAverage P D hD = 0 := by
  let _ := D.finite
  have h : x ∈ group G s P.T := by
    apply (mem_slice_iff P Q hl hx).mpr
    apply (P.T.inv_mem_iff).mp
    rw [← hv]
    exact P.T.pow_mem (hD.le (D.base.chart.coord v).property) _
  obtain ⟨f,hf'⟩ := permute_lifts P D hD h
  have hsum : (∑ i, (signTerm P D hD i : ℂ)) = 0 := by
    by_contra hn
    apply hv'
    apply mul_left_cancel₀ hn
    rw [mul_one,Finset.sum_mul]
    exact Fintype.sum_equiv f _ _ fun i => (translate_term P Q D hD hl ha hs hf he hx v hv
      i (f i) (hf' i)).symm
  apply Complex.ofReal_injective
  rw [regularAverage,Complex.ofReal_mul,Complex.ofReal_sum,hsum,mul_zero,Complex.ofReal_zero]

include hD hl in
theorem twisted_zero (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (hm : Matches G Q D.base hf hn)
    (he : ¬WeylDisplacement.even Q) :
    RegularComparison.twisted hf P D hD = 0 := by
  unfold RegularComparison.twisted
  split
  next he' =>
    by_contra h
    apply he
    apply hm.ambient hr hs P hD hl
    intro v hv
    by_contra hv'
    obtain ⟨x,hx⟩ := (displacement Q.chart hn).range.inv_mem hv
    apply h
    exact cancellation P Q D hD hl hr.1 hs hf he' x.property v
      (by rw [← inv_inj,inv_inv]; exact hx.symm) hv'
  next => rfl

include hD hl in
theorem term_at_base (ha : Algebraic G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (hm : Matches G Q D.base hf hn)
    (he : WeylDisplacement.even Q) (i : D.W) (hd : (D.action i - 1).det ≠ 0)
    (hb : b ∈ group G s P.T) (hc : b*s = s*b) (hx : D.rep i*b⁻¹ ∈ Q.T) :
    signTerm P D hD i = (rootSign (roots G D s) (D.action i) : ℝ) := by
  obtain ⟨u,hu,hu',hk,hi⟩ := regular_sign P D hD ha hs i hd
  obtain ⟨v,hv,e⟩ := translate_sign P Q D hD hl ha hx hb (self P.T s) hf hc i
    (by simp [mul_assoc]) hu hu' hk
  have h : point D.base v ^ 2 ∈ (displacement Q.chart hn).range := by
    rw [hv]
    exact Subgroup.inv_mem _ ⟨⟨_,hx⟩,rfl⟩
  apply Complex.ofReal_injective
  rw [hi,e,hm.lift (hD.le.trans hl) he v h,mul_one,Complex.ofReal_ratCast]

include hD in
theorem order_slice (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) :
    componentOrder (group G s P.T) = Nat.card D.W := by
  let _ := D.finite
  have hN : group G s P.T ≤ Subgroup.normalizer (D.base.T : Set _) := by
    rw [hD]; exact fun _ h => h.2.1
  rw [NormalizerOrbit.count_eq D le_rfl hN ((identity hr hs hf P).trans hD.symm),
    WeylRestriction.count,Nat.card_eq_fintype_card]
  simp [show ∀ i, D.rep i ∈ group G s P.T from fun i => (D.mem i).1]

include hD hl in
theorem twisted_formula (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (hm : Matches G Q D.base hf hn)
    (ε : ℝ)
    (lift : ∀ i, (D.action i - 1).det ≠ 0 →
      ∃ b ∈ group G s P.T, b*s = s*b ∧ D.rep i*b⁻¹ ∈ Q.T)
    (sign : ∀ i, (D.action i - 1).det ≠ 0 → (rootSign (roots G D s) (D.action i) : ℝ) = ε) :
    RegularComparison.twisted hf P D hD =
      if WeylDisplacement.even Q then
        (Nat.card D.W : ℝ)⁻¹ * (Nat.card {i : D.W // (D.action i - 1).det ≠ 0} * ε)
      else 0 := by
  let _ := D.finite
  by_cases he : WeylDisplacement.even Q
  · have h (i : D.W) : signTerm P D hD i = if (D.action i - 1).det ≠ 0 then ε else 0 := by
      by_cases hd : (D.action i - 1).det ≠ 0
      · obtain ⟨b,hb,hc,hx⟩ := lift i hd
        rw [ite_eq_left hd,term_at_base P Q D hD hl hr.1 hs hf hn hm he i hd hb hc hx,sign i hd]
      · rw [ite_eq_right hd,signTerm,dite_eq_right hd]
    rw [ite_eq_left he,RegularComparison.twisted,ite_eq_left (hm.even (hD.le.trans hl) he),
      regularAverage,order_slice P D hD hr hs hf]
    simp_rw [h]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card
      (α := {i : D.W // (D.action i - 1).det ≠ 0}),Fintype.card_subtype]
  · rw [ite_eq_right he,twisted_zero P Q D hD hl hr hs hf hn hm he]

end Langlands.Stabilization.StandardModel.RegularSlice
