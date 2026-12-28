import Langlands.Stabilization.StandardModel.SliceSpectrum

/-! Variation of the root sign between fixed points on a translate. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceSpectrum

open Endoscopy.Parameter Coefficient WeylCoordinates
open RootParity (Points chi)
open WeylDisplacement (point)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {t b : ComplexGL n}
  {P : BasedTorus A}

def flip (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (F : Change P.chart P.chart b)
    (a : Fin P.chart.rank → ℤ) : Prop := positive G P (-F.lattice a)

def factor (G : Subgroup (ComplexGL n)) (P : BasedTorus A) (F : Change P.chart P.chart b)
    (y : Points P.chart.rank) (p : Label P) : ℂ :=
  if flip G P F p.1 ∧ chi p.1 y = p.2 then -1 else 1

theorem factors (ha : Algebraic G) (hb : b ∈ G) (hc : b*t = t*b)
    (D : WeylFibre A A) (F : Change D.base.chart D.base.chart b)
    (M : Matrix (Fin D.base.chart.rank) (Fin D.base.chart.rank) ℤ)
    (hM : ∀ a, F.lattice a = M.mulVec a) (hf : IsOfFinOrder t)
    (y : Points D.base.chart.rank) (hy : ∀ a, chi (F.lattice a) y = chi a y) :
    (rootSign (SliceNormalizer.roots G D (t * point D.base y)) M : ℂ) =
      ∏ p ∈ pairs G D.base t hf, factor G D.base F y p := by
  let B := SliceNormalizer.roots G D (t * point D.base y)
  let Y := (pairs G D.base t hf).filter fun p => flip G D.base F p.1 ∧ chi p.1 y = p.2
  have he (a) : a ∈ B.filter (fun a => -M.mulVec a ∈ B) ↔ (a,chi a y) ∈ Y := by
    unfold B Y
    rw [Finset.mem_filter,Finset.mem_filter,mem]
    simp only [roots ha,← hM,RootParity.neg,hy,flip,and_true]
    have h := transform hb hc F (-a,(chi a y)⁻¹)
    simp only [map_neg] at h
    rw [← h]
    tauto
  have hcard : (B.filter fun a => -M.mulVec a ∈ B).card = Y.card := by
    apply Finset.card_bij (fun a _ => (a,chi a y))
    · exact fun a h => (he a).mp h
    · exact fun _ _ _ _ h => congrArg Prod.fst h
    · rintro ⟨a,u⟩ h
      have hu : chi a y = u := (Finset.mem_filter.mp h).2.2
      subst u
      exact ⟨a,(he a).mpr h,rfl⟩
  unfold rootSign
  rw [hcard]
  simp only [factor,← Finset.prod_filter,Finset.prod_const,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Y]

def J (x : ℂ) := if x = 1 then (1 : ℂ) else 1-x

theorem J_ne (x : ℂ) : J x ≠ 0 := by
  unfold J
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (Ne.symm (by assumption))

def adjust (l x : ℂ) := J (x^2 / l) / (x * J (1 / l))

theorem adjust_ne (l : ℂ) {x : ℂ} (h : x ≠ 0) : adjust l x ≠ 0 :=
  div_ne_zero (J_ne _) (mul_ne_zero h (J_ne _))

theorem adjust_mul (l x : ℂ) {v : ℂ} (hv : v^2 = 1) : adjust l (v*x) = v * adjust l x := by
  have hi : v⁻¹ = v := (eq_inv_of_mul_eq_one_left (by rwa [← sq] : v*v = 1)).symm
  rw [adjust,adjust,mul_pow,hv,one_mul,div_eq_mul_inv,div_eq_mul_inv (J _),mul_inv,mul_inv,hi]
  ring

theorem J_inv {x : ℂ} (hx : x ≠ 0) :
    J x⁻¹ = (if x = 1 then (1 : ℂ) else -1) * x⁻¹ * J x := by
  by_cases h : x = 1
  · simp [J,h]
  · simp only [J,inv_eq_one,ite_eq_right h]; field_simp; ring

theorem adjust_inv {l x : ℂ} (hl : l ≠ 0) (hx : x ≠ 0) :
    (if x^2 = l then (-1 : ℂ) else 1) * adjust l⁻¹ x⁻¹ =
      (if 1 = l then (-1 : ℂ) else 1) * adjust l x := by
  have h : (x⁻¹)^2 / l⁻¹ = (x^2/l)⁻¹ := by rw [inv_pow,inv_div_inv,inv_div]
  have h' : (1 : ℂ) / l⁻¹ = (1/l)⁻¹ := by simp
  rw [adjust,adjust,h,h',J_inv (div_ne_zero (pow_ne_zero _ hx) hl),J_inv (div_ne_zero one_ne_zero hl)]
  simp only [div_eq_one_iff_eq hl]
  have hn := J_ne (1/l)
  split_ifs <;> field_simp

def test (P : BasedTorus A) (z : Points P.chart.rank) (p : Label P) :=
  adjust p.2 (chi p.1 z)

theorem local_factor (F : Change P.chart P.chart b) (z v : Points P.chart.rank)
    (hv : v^2 = 1) (p : Label P) (hp : occurs G P t p)
    (h : chi (F.lattice p.1) z = chi p.1 (v*z)) :
    factor G P F (z^2) p * test P z (orient G P F p) =
      factor G P F 1 p * chi p.1 v * test P z p := by
  have hs : (chi p.1 v)^2 = 1 := by rw [← map_pow,hv,map_one]
  have hn := RootParity.ne p.1 z
  by_cases he : positive G P (-F.lattice p.1)
  · simp only [factor,flip,he,true_and,orient,↓reduceIte,test,RootParity.neg,h,map_mul,map_pow,map_one]
    have hi : (chi p.1 v)⁻¹ = chi p.1 v :=
      (eq_inv_of_mul_eq_one_left (by rwa [← sq] : chi p.1 v * chi p.1 v = 1)).symm
    rw [mul_inv,hi,adjust_mul _ _ hs,mul_left_comm,adjust_inv hp.ne hn]
    ring
  · simp [factor,flip,he,orient,test,h,map_mul,adjust_mul _ _ hs]

theorem sign (ha : Algebraic G) (hb : b ∈ G) (hc : b*t = t*b)
    (D : WeylFibre A A) (F : Change D.base.chart D.base.chart b)
    (M : Matrix (Fin D.base.chart.rank) (Fin D.base.chart.rank) ℤ)
    (hM : ∀ a, F.lattice a = M.mulVec a) (hf : IsOfFinOrder t)
    (z v : Points D.base.chart.rank) (hv : v^2 = 1)
    (h : ∀ a, chi (F.lattice a) z = chi a (v*z)) :
    (rootSign (SliceNormalizer.roots G D (t*point D.base (z^2))) M : ℂ) =
      (rootSign (SliceNormalizer.roots G D t) M : ℂ) * parity G D.base t hf v := by
  have hy (a) : chi (F.lattice a) (z^2) = chi a (z^2) := by
    rw [map_pow,h,← map_pow,mul_pow,hv,one_mul]
  have h1 := factors ha hb hc D F M hM hf 1 (fun _ => by simp)
  rw [map_one,mul_one] at h1
  rw [factors ha hb hc D F M hM hf _ hy,h1,parity,MonoidHom.finsetProd_apply]
  have hn : ∀ p ∈ pairs G D.base t hf, test D.base z p ≠ 0 :=
    fun p _ => adjust_ne p.2 (RootParity.ne p.1 z)
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr hn)
  conv_lhs => rw [← permute hb hc F hf (test D.base z)]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => local_factor F z v hv p (mem.mp hp).1 (h _)

theorem weyl (ha : Algebraic G) (D : WeylFibre A A) (w : D.W)
    (hb : D.rep w ∈ G) (hc : D.rep w*t = t*D.rep w) (hf : IsOfFinOrder t)
    {z v : Points D.base.chart.rank} (hv : v^2 = 1) (hm : WeylDisplacement.Move D w z v) :
    (rootSign (SliceNormalizer.roots G D (t*point D.base (z^2))) (D.action w) : ℂ) =
      (rootSign (SliceNormalizer.roots G D t) (D.action w) : ℂ) * parity G D.base t hf v := by
  obtain ⟨F⟩ := change_exists D.base.chart D.base.chart (Subgroup.mem_normalizer_iff.mp (D.mem w).2)
  have hM (a) : F.lattice a = (D.action w).mulVec a := by
    apply character_inj
    intro y
    obtain ⟨u,rfl⟩ := F.points.surjective y
    rw [D.induced w a _ u (by rw [F.conjugate]; group)]
    exact F.pairing _ _
  apply sign ha hb hc D F _ hM hf _ _ hv
  intro a
  rw [hM]
  exact D.induced w a _ _ hm

end Langlands.Stabilization.StandardModel.SliceSpectrum
