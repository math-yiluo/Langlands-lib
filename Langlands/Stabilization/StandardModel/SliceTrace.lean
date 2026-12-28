import Langlands.Stabilization.StandardModel.SliceParity

/-! The parity character and the trace on a fixed translate. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceSpectrum

open Endoscopy.Parameter Coefficient MatrixTangentLie
open WeylDisplacement (point Move)
open WeylTorusSum (fixed)
open RootParity (Points chi)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {t : ComplexGL n}
  {P : BasedTorus A} {p : Label P} {D : WeylFibre A A} {w : D.W}

def shift (P : BasedTorus A) (z : Points P.chart.rank) (p : Label P) : Label P :=
  (p.1,p.2 * chi p.1 z⁻¹)

theorem shift_inv (z : Points P.chart.rank) (p : Label P) : shift P z⁻¹ (shift P z p) = p := by
  simp [shift,mul_assoc,inv_mul_cancel₀ (RootParity.ne p.1 z)]

theorem shift_occurs (z : Points P.chart.rank) (h : occurs G P t p) :
    occurs G P (t*point P z) (shift P z p) := by
  obtain ⟨hn,X,hx,ht,hw,he⟩ := h
  refine ⟨hn,X,hx,ht,hw,?_⟩
  have h : adj (point P z⁻¹) X = chi p.1 z⁻¹ • X := WeylRestriction.adj_weight P hw _
  rw [mul_inv_rev,adj_mul,he,adj_smul,← map_inv,h,smul_smul]
  rfl

theorem shift_mem {hf : IsOfFinOrder t} {z : Points P.chart.rank}
    (hf' : IsOfFinOrder (t*point P z)) (hp : p ∈ pairs G P t hf) :
    shift P z p ∈ pairs G P (t*point P z) hf' := by
  obtain ⟨h,h',he⟩ := mem.mp hp
  refine mem.mpr ⟨shift_occurs z h,?_,he⟩
  simpa only [shift,RootParity.neg,mul_inv] using shift_occurs z h'

theorem shift_parity (G : Subgroup (ComplexGL n)) (P : BasedTorus A)
    (hf : IsOfFinOrder t) (z : Points P.chart.rank) (hf' : IsOfFinOrder (t*point P z)) :
    parity G P (t*point P z) hf' = parity G P t hf := by
  have h : t * point P z * point P z⁻¹ = t := by simp
  have hi {p} (hp : p ∈ pairs G P (t*point P z) hf') : shift P z⁻¹ p ∈ pairs G P t hf := by
    have hf'' : IsOfFinOrder (t * point P z * point P z⁻¹) := h.symm ▸ hf
    simpa only [h] using shift_mem (z := z⁻¹) hf'' hp
  symm
  exact Finset.prod_bij' (fun p _ => shift P z p) (fun p _ => shift P z⁻¹ p)
    (fun _ h => shift_mem hf' h) (fun _ h => hi h) (fun p _ => shift_inv z p)
    (fun p _ => by simpa using shift_inv z⁻¹ p) (fun _ _ => rfl)

def even (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (t : ComplexGL n)
    (hf : IsOfFinOrder t) : Prop := ∀ v, v^2 = 1 → parity G P t hf v = 1

def signAt (G : Subgroup (ComplexGL n)) (D : WeylFibre A A) (w : D.W) (t : ComplexGL n)
    (y : fixed D w) : ℂ := (rootSign (SliceNormalizer.roots G D (t*y.val)) (D.action w) : ℂ)

theorem translate (ha : Algebraic G) (hb : D.rep w ∈ G) (hc : D.rep w*t = t*D.rep w)
    (hf : IsOfFinOrder t) {z v : Points D.base.chart.rank} (h : Move D w z v) (hv : v^2 = 1)
    (x : fixed D w) : signAt G D w t (⟨_,h.fixed hv⟩ * x) =
      parity G D.base t hf v * signAt G D w t x := by
  obtain ⟨y,u,hy,hm,hu⟩ := WeylDisplacement.lift x
  have hxy : (⟨_,h.fixed hv⟩ * x : fixed D w).val = point D.base ((z*y)^2) := by
    rw [mul_pow,map_mul,hy]; rfl
  rw [signAt,signAt,hxy,← hy,weyl ha D w hb hc hf hu hm,
    weyl ha D w hb hc hf (by rw [mul_pow,hv,hu,mul_one]) (h.mul hm),map_mul]
  ring

theorem vanish (ha : Algebraic G) (hb : D.rep w ∈ G) (hc : D.rep w*t = t*D.rep w)
    (hf : IsOfFinOrder t) (hd : (D.action w - 1).det ≠ 0) (ho : ¬even G D.base t hf)
    [Fintype (fixed D w)] : ∑ x, signAt G D w t x = 0 := by
  unfold even at ho
  push Not at ho
  obtain ⟨v,hv,hne⟩ := ho
  obtain ⟨z,hz⟩ := WeylDisplacement.full D w hd v
  let u : fixed D w := ⟨_,hz.fixed hv⟩
  have he : parity G D.base t hf v * (∑ x, signAt G D w t x) = ∑ x, signAt G D w t x := by
    rw [Finset.mul_sum,← Equiv.sum_comp (Equiv.mulLeft u) (signAt G D w t)]
    exact Finset.sum_congr rfl fun x _ => (translate ha hb hc hf hz hv x).symm
  by_contra h
  exact hne ((mul_eq_right₀ h).mp he)

theorem value (ha : Algebraic G) (hb : D.rep w ∈ G) (hc : D.rep w*t = t*D.rep w)
    (hf : IsOfFinOrder t) (hd : (D.action w - 1).det ≠ 0) :
    SliceNormalizer.atFixed G D w hd t = if even G D.base t hf then
      (rootSign (SliceNormalizer.roots G D t) (D.action w) : ℝ) else 0 := by
  let _ : Finite (fixed D w) := InfiniteCenter.fixed_finite D w hd
  let _ := Fintype.ofFinite (fixed D w)
  unfold SliceNormalizer.atFixed
  apply Complex.ofReal_injective
  push_cast
  by_cases he : even G D.base t hf
  · rw [ite_eq_left he,Complex.ofReal_ratCast]
    have h (x : fixed D w) : signAt G D w t x =
        (rootSign (SliceNormalizer.roots G D t) (D.action w) : ℂ) := by
      obtain ⟨z,v,hz,hm,hv⟩ := WeylDisplacement.lift x
      rw [signAt,← hz,weyl ha D w hb hc hf hv hm,he v hv,mul_one]
    change (∑ x, signAt G D w t x) * ((D.action w - 1).det.natAbs : ℂ)⁻¹ = _
    simp_rw [h]
    rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,WeylDisplacement.order D w hd,
      nsmul_eq_mul,mul_comm ((D.action w - 1).det.natAbs : ℂ),mul_assoc,mul_inv_cancel₀,mul_one]
    exact_mod_cast Int.natAbs_ne_zero.mpr hd
  · rw [ite_eq_right (fun h => he h),Complex.ofReal_zero]
    change (∑ x, signAt G D w t x) * ((D.action w - 1).det.natAbs : ℂ)⁻¹ = _
    rw [vanish ha hb hc hf hd he,zero_mul]

end Langlands.Stabilization.StandardModel.SliceSpectrum

namespace Langlands.Stabilization.StandardModel.SliceNormalizer

open Endoscopy.Parameter Coefficient CommutingPair SigmaRecursion

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s : ComplexGL n}
  (P : BasedTorus (cent G s)) (D : WeylFibre (group G s P.T) (group G s P.T))
  (hD : D.base.T = P.T)

def signTerm (hD : D.base.T = P.T) (w : D.W) : ℝ :=
  if hd : (D.action w - 1).det ≠ 0 then
    (rootSign (roots G D (exists_fixed P D hD w hd).choose) (D.action w) : ℝ)
  else 0

def regularAverage (hD : D.base.T = P.T) : ℝ :=
  let _ := D.finite
  (componentOrder (group G s P.T) : ℝ)⁻¹ * ∑ w : D.W, signTerm P D hD w

include hD in
theorem value (ha : Algebraic G) (hs : s ∈ G) (hf : IsOfFinOrder s) (w : D.W) :
    affineWeight P D hD w =
      if SliceSpectrum.even G D.base s hf then signTerm P D hD w else 0 := by
  unfold affineWeight signTerm
  by_cases hd : (D.action w - 1).det ≠ 0
  · rw [dite_eq_left hd,dite_eq_left hd]
    let t := (exists_fixed P D hD w hd).choose
    obtain ⟨ht,hw⟩ := (exists_fixed P D hD w hd).choose_spec
    have htf : IsOfFinOrder t := torsion (mem_group hs (component hs P ht))
      (relevant P D hD w hd ha ht hw)
    have hb := neutral_le_self _ hw.1.1
    have hc : D.rep w*t = t*D.rep w := Subgroup.mem_centralizer_singleton_iff.mp hw.2
    have hp : SliceSpectrum.parity G D.base t htf = SliceSpectrum.parity G D.base s hf := by
      have hm : t ∈ TorsionCoset.coset s P.T := ht
      obtain ⟨a,ha,he⟩ := hm
      obtain ⟨z,rfl⟩ := WeylDisplacement.covers D.base (hD.ge ha)
      have aux (x) (hx : IsOfFinOrder x) (h : s*WeylDisplacement.point D.base z = x) :
          SliceSpectrum.parity G D.base x hx = SliceSpectrum.parity G D.base s hf := by
        subst x
        exact SliceSpectrum.shift_parity _ _ _ _ _
      exact aux t htf he
    rw [SliceSpectrum.value ha hb hc htf hd]
    simp only [SliceSpectrum.even,hp]
    rfl
  · simp [hd]

include hD in
theorem twisted_sum (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) {R}
    (hR : Reps G s R) :
    WeylExchange.sum G 1 R =
      if SliceSpectrum.even G D.base s hf then regularAverage P D hD else 0 := by
  let _ := D.finite
  rw [fixed_sum P D hD hr hs hf hR]
  by_cases he : SliceSpectrum.even G D.base s hf <;>
    simp [value P D hD hr.1 hs hf,he,regularAverage]

end Langlands.Stabilization.StandardModel.SliceNormalizer
