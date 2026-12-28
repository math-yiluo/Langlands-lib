import Langlands.Stabilization.StandardModel.CountableLocus
import Langlands.Stabilization.StandardModel.NeutralAlgebraic

/-! # Finiteness of the component group of a complex algebraic matrix group -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.FiniteComponents

open Endoscopy.Parameter Coefficient MvPolynomial EigenvalueGroup CountableLocus

variable {n : ℕ} {G : Subgroup (ComplexGL n)}

private theorem pass (ha : Algebraic G) {x : ComplexGL n} (hx : x ∈ G)
    (h : ∀ i, eval (matrixCoords x) (equation n i) ≠ 0) : x ∈ neutral G := by
  obtain ⟨L⟩ := ExponentialPolynomials.logarithms (fg x) (free x h)
  exact MatrixInterpolation.mem_neutral L ha hx (covered x) (covered_inv x)

theorem separated (ha : Algebraic G) {T : Type} (f : T → G)
    (hf : ∀ i j, (f i).val * (f j).val⁻¹ ∈ neutral G → i = j) : Finite T := by
  by_contra h
  let _ : Infinite T := ⟨h⟩
  obtain ⟨s,hs,hd⟩ := thin (fun t => matrixCoords (f t).val)
  let _ : Infinite s := hs.to_subtype
  obtain ⟨i,j,hij⟩ := exists_pair_ne s
  let g (b : Bool) : G := if b then f i else f j
  choose p hp using fun k : Bool × Tests =>
    matrixCoords_translate (1 : ComplexGL n) (g k.1).val⁻¹ (equation n k.2)
  have he (k : Bool × Tests) :
      ∀ᶠ t : s in Filter.cofinite, eval (matrixCoords (f t).val) (p k) ≠ 0 := by
    apply hd
    refine ⟨if k.1 then i else j, ?_⟩
    rw [hp,one_mul,show f (if k.1 then i else j).val = g k.1 by cases k.1 <;> rfl,
      mul_inv_cancel]
    exact nonzero n k.2
  obtain ⟨v,hv,hp'⟩ := simultaneous (fun t : s => matrixCoords (f t).val) p he
  have hm : v ∈ matrixLocus (G : Set (ComplexGL n)) := by
    rw [← ha.locus]
    apply mem_zeroLocus_iff.mpr
    intro q hq
    apply hv
    change ∀ᶠ t : s in Filter.cofinite, eval (matrixCoords (f t).val) q = 0
    exact Filter.Eventually.of_forall fun t : s =>
      mem_vanishingIdeal_iff.mp hq _ ⟨_,(f t).property,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hm
  have hn (b : Bool) : x * (g b).val⁻¹ ∈ neutral G := by
    apply pass ha (G.mul_mem hx (G.inv_mem (g b).property))
    intro k
    have h := hp' (b,k)
    rwa [hp,one_mul] at h
  have hu := (neutral G).mul_mem ((neutral G).inv_mem (hn true)) (hn false)
  apply hij
  apply Subtype.ext
  apply hf
  simpa [g, mul_assoc] using hu

theorem finite (ha : Algebraic G) : Finite (G ⧸ Subgroup.connectedComponentOfOne G) := by
  let N := Subgroup.connectedComponentOfOne G
  choose f hf using (QuotientGroup.mk_surjective (s := N))
  apply separated ha f
  rintro i j ⟨u,hu,he⟩
  have he' : u = f i / f j := Subtype.ext he
  have hm : f i / f j ∈ N := he' ▸ hu
  exact (hf i).symm.trans ((QuotientGroup.eq_iff_div_mem.mpr hm).trans (hf j))

theorem order_ne_zero (ha : Algebraic G) : componentOrder G ≠ 0 :=
  Subgroup.index_ne_zero_iff_finite.mpr (finite ha)

end Langlands.Stabilization.StandardModel.FiniteComponents
