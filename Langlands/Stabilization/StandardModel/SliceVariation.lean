import Langlands.Stabilization.StandardModel.SliceTrace

/-! # Variation of the sign when the normalizer lift changes -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceSpectrum

open Endoscopy.Parameter Coefficient WeylCoordinates
open RootParity (Points chi)
open WeylDisplacement (point)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {t b c : ComplexGL n}
  {P : BasedTorus A}

def eigenFactor (G : Subgroup (ComplexGL n)) (P : BasedTorus A)
    (F : Change P.chart P.chart b) (p : Label P) : ℂ :=
  if flip G P F p.1 then -p.2 else 1

theorem eigenFactor_mul (F : Change P.chart P.chart b) (p : Label P) (hp : occurs G P t p) :
    eigenFactor G P F p * J (orient G P F p).2 = factor G P F 1 p * J p.2 := by
  by_cases h : positive G P (-F.lattice p.1)
  · simp only [eigenFactor,factor,flip,orient,h,↓reduceIte,true_and,map_one,J_inv hp.ne]
    have hn := hp.ne
    by_cases hl : p.2 = 1
    · simp [hl]
    · simp only [ite_eq_right hl,ite_eq_right (Ne.symm hl)]
      field_simp
  · simp [eigenFactor,factor,flip,orient,h]

theorem eigen_product (ha : Algebraic G) (hb : b ∈ G) (hc : b*t = t*b)
    (D : WeylFibre A A) (F : Change D.base.chart D.base.chart b)
    (M : Matrix (Fin D.base.chart.rank) (Fin D.base.chart.rank) ℤ)
    (hM : ∀ a, F.lattice a = M.mulVec a) (hf : IsOfFinOrder t) :
    (rootSign (SliceNormalizer.roots G D t) M : ℂ) =
      ∏ p ∈ pairs G D.base t hf, eigenFactor G D.base F p := by
  have h := factors ha hb hc D F M hM hf 1 (fun _ => by simp)
  rw [map_one,mul_one] at h
  rw [h]
  have hn : ∀ p ∈ pairs G D.base t hf, J p.2 ≠ 0 := fun _ _ => J_ne _
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr hn)
  conv_rhs => rw [← permute hb hc F hf (fun p => J p.2)]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => (eigenFactor_mul F p (mem.mp hp).1).symm

theorem eigen_shift (G : Subgroup (ComplexGL n)) (P : BasedTorus A)
    (F : Change P.chart P.chart b) (E : Change P.chart P.chart c)
    (he : ∀ a, E.lattice a = F.lattice a) (z : Points P.chart.rank) (p : Label P) :
    eigenFactor G P E (shift P (z^2) p) * chi p.1 z =
      eigenFactor G P F p * chi (orient G P F p).1 (F.points z) := by
  have h : chi (F.lattice p.1) (F.points z) = chi p.1 z := F.pairing _ _
  by_cases hp : positive G P (-F.lattice p.1)
  · simp only [eigenFactor,flip,shift,he,hp,↓reduceIte,orient,RootParity.neg,h,map_inv,map_pow]
    have hn := RootParity.ne p.1 z
    field_simp
  · simp [eigenFactor,flip,shift,he,hp,orient,h]

theorem variation (ha : Algebraic G) (hb : b ∈ G) (hc : b*t = t*b)
    (D : WeylFibre A A) (F : Change D.base.chart D.base.chart b)
    (E : Change D.base.chart D.base.chart c)
    (M : Matrix (Fin D.base.chart.rank) (Fin D.base.chart.rank) ℤ)
    (hF : ∀ a, F.lattice a = M.mulVec a) (hE : ∀ a, E.lattice a = M.mulVec a)
    (hf : IsOfFinOrder t) (z : Points D.base.chart.rank)
    (hk : c ∈ G) (hl : c*(t*point D.base (z^2)) = t*point D.base (z^2)*c)
    (hf' : IsOfFinOrder (t*point D.base (z^2))) :
    (rootSign (SliceNormalizer.roots G D (t*point D.base (z^2))) M : ℂ) =
      (rootSign (SliceNormalizer.roots G D t) M : ℂ) *
        parity G D.base t hf (F.points z * z⁻¹) := by
  have he (a) := (hE a).trans (hF a).symm
  have hs : ∏ p ∈ pairs G D.base (t*point D.base (z^2)) hf', eigenFactor G D.base E p =
      ∏ p ∈ pairs G D.base t hf, eigenFactor G D.base E (shift D.base (z^2) p) := by
    have h : t * point D.base (z^2) * point D.base (z^2)⁻¹ = t := by simp
    have hi {p} (hp : p ∈ pairs G D.base (t*point D.base (z^2)) hf') :
        shift D.base (z^2)⁻¹ p ∈ pairs G D.base t hf := by
      have hf'' : IsOfFinOrder (t * point D.base (z^2) * point D.base (z^2)⁻¹) := h.symm ▸ hf
      simpa only [h] using shift_mem (z := (z^2)⁻¹) hf'' hp
    symm
    exact Finset.prod_bij' (fun p _ => shift D.base (z^2) p) (fun p _ => shift D.base (z^2)⁻¹ p)
      (fun _ h => shift_mem hf' h) (fun _ h => hi h) (fun p _ => shift_inv (z^2) p)
      (fun p _ => by simpa using shift_inv (z^2)⁻¹ p) (fun _ _ => rfl)
  rw [eigen_product ha hb hc D F M hF hf,eigen_product ha hk hl D E M hE hf',hs,
    map_mul,map_inv,← mul_assoc,← div_eq_mul_inv]
  have hn : parity G D.base t hf z ≠ 0 := by
    rw [parity,MonoidHom.finsetProd_apply]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => RootParity.ne _ _
  rw [eq_div_iff hn,parity,MonoidHom.finsetProd_apply,MonoidHom.finsetProd_apply]
  conv_rhs => rw [← permute hb hc F hf (fun p => chi p.1 (F.points z))]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => eigen_shift G D.base F E he z p

end Langlands.Stabilization.StandardModel.SliceSpectrum
