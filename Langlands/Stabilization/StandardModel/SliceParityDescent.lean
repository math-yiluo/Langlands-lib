import Langlands.Stabilization.StandardModel.SliceFull

/-! # Descent of the parity test to a regular slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient SigmaRecursion
open WeylDisplacement (point covers)
open RootParity (Points)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s : ComplexGL n}

/-- The ambient product is invariant under the component action and restricts
to the product over the labels of the slice. -/
structure Matches (G : Subgroup (ComplexGL n)) (Q : BasedTorus G) (B : BasedTorus A)
    (hf : IsOfFinOrder s) (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) : Prop where
  restrict : ∀ u v, point Q u = point B v →
    RootParity.parity Q u = SliceSpectrum.parity G B s hf v
  trivial : ∀ u, point Q u ∈ (displacement Q.chart hn).range → RootParity.parity Q u = 1

variable {Q : BasedTorus G} {B : BasedTorus A} {hf : IsOfFinOrder s}
  {hn : s ∈ Subgroup.normalizer (Q.T : Set _)}

theorem power_range (Q : BasedTorus G) (hn : s ∈ Subgroup.normalizer (Q.T : Set _))
    {x : ComplexGL n} (hx : x ∈ (displacement Q.chart hn).range) :
    ∃ y ∈ (displacement Q.chart hn).range, y^2 = x := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨z,hz,he⟩ := root Q.chart (show 0 < 2 by decide) t.property
  have h : (⟨z,hz⟩ : Q.T)^2 = t := Subtype.ext he
  exact ⟨_,⟨⟨z,hz⟩,rfl⟩,by rw [← map_pow,h]⟩

theorem Matches.lift (h : Matches G Q B hf hn) (hl : B.T ≤ Q.T)
    (he : WeylDisplacement.even Q) (v : Points B.chart.rank)
    (hv : point B v ^ 2 ∈ (displacement Q.chart hn).range) :
    SliceSpectrum.parity G B s hf v = 1 := by
  obtain ⟨y,hy,hy'⟩ := power_range Q hn hv
  obtain ⟨u,hu⟩ := covers Q (range_le Q.chart hn hy)
  obtain ⟨w,hw⟩ := covers Q (t := point B v) (hl (B.chart.coord v).property)
  have h2 : (w*u⁻¹)^2 = 1 := by
    apply WeylDisplacement.injective Q
    rw [mul_pow,inv_pow,map_mul,map_inv,map_pow,map_pow,map_one,hu,hw,hy',mul_inv_cancel]
  have hwu := he _ h2
  rw [map_mul,map_inv,h.trivial u (hu.symm ▸ hy),inv_one,mul_one,h.restrict w v hw] at hwu
  exact hwu

theorem Matches.even (h : Matches G Q B hf hn) (hl : B.T ≤ Q.T)
    (he : WeylDisplacement.even Q) : SliceSpectrum.even G B s hf := by
  intro v hv
  apply h.lift hl he
  rw [← map_pow,hv,map_one]
  exact Subgroup.one_mem _

theorem Matches.ambient (h : Matches G Q B hf hn) (hr : Reductive G) (hs : s ∈ G)
    (P : BasedTorus (cent G s)) (hB : B.T = P.T) (hl : P.T ≤ Q.T)
    (he : ∀ v, point B v ^ 2 ∈ (displacement Q.chart hn).range →
      SliceSpectrum.parity G B s hf v = 1) : WeylDisplacement.even Q := by
  intro u hu
  obtain ⟨a,ha,b,hb,e⟩ := decompose P Q hr hs hf hl hn (x := point Q u) (Q.chart.coord u).property
  obtain ⟨v,hv⟩ := covers B (hB.ge ha)
  obtain ⟨w,hw⟩ := covers Q (hl ha)
  obtain ⟨y,hy⟩ := covers Q (range_le Q.chart hn hb)
  have hu' : y*w = u := WeylDisplacement.injective Q (by rw [map_mul,hy,hw,e])
  have h2 : point B v ^ 2 ∈ (displacement Q.chart hn).range := by
    have hw' : w^2 = (y^2)⁻¹ := by
      rw [← hu',mul_pow] at hu
      exact eq_inv_of_mul_eq_one_right hu
    rw [hv,← hw,← map_pow,hw',map_inv,map_pow,hy]
    exact Subgroup.inv_mem _ (Subgroup.pow_mem _ hb _)
  rw [← hu',map_mul,h.trivial y (hy.symm ▸ hb),one_mul,h.restrict w v (hw.trans hv.symm),he v h2]

theorem parity_equal {B : BasedTorus A} (he : SliceSpectrum.even G B s hf)
    {v w : Points B.chart.rank} (h : point B v ^ 2 = point B w ^ 2) :
    SliceSpectrum.parity G B s hf v = SliceSpectrum.parity G B s hf w := by
  have h2 : (v*w⁻¹)^2 = 1 := by
    apply WeylDisplacement.injective B
    rw [mul_pow,inv_pow,map_mul,map_inv,map_pow,map_pow,map_one,h,mul_inv_cancel]
  have h' := he _ h2
  rw [map_mul,map_inv] at h'
  rw [← div_eq_mul_inv] at h'
  exact (div_eq_one_iff_eq (by
    rw [SliceSpectrum.parity,MonoidHom.finsetProd_apply]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => RootParity.ne _ _)).mp h'

end Langlands.Stabilization.StandardModel.RegularSlice
