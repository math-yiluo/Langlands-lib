import Langlands.Stabilization.StandardModel.TorusCentralizer
import Mathlib.Analysis.Complex.Convex

/-! Zariski density of torsion points with the centralizer of the whole torus. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularTorsion

open Endoscopy.Parameter LaurentImage WeylCoordinates PolynomialDensity

variable {d n : ℕ} {T : Subgroup (ComplexGL n)}

theorem continuous {f : Points d → ℂ} (hf : f ∈ functions d) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact continuous_finsetProd _ fun i _ =>
      Units.continuous_val.comp ((continuous_apply i).zpow (a i))
  | zero => exact continuous_const
  | add _ _ _ _ h k => exact h.add k
  | smul _ _ _ h => exact continuous_const.smul h

theorem torsion {f : Points d → ℂ} (hf : f ∈ functions d)
    (h : ∀ z, IsOfFinOrder z → f z = 0) : ∀ z, f z = 0 := by
  obtain ⟨p,hp⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have he (z) : ∑ a : p.support, torusCharacter a.val z * p a.val = f z := by
    rw [Finset.sum_coe_sort p.support (fun a => torusCharacter a z * p a)]
    simpa [Finsupp.sum,Finset.sum_apply,mul_comm] using congrFun hp z
  obtain ⟨z,hz,hi⟩ := TorsionSeparation.exists_point p.support
  let A (a : p.support) : TangentExp.Mat 1 := Matrix.of fun _ _ => p a.val
  have hv := TorusCentralizer.coefficients hi A (fun k => by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, A, Matrix.of_apply, smul_eq_mul,
      he,h (z^k) hz.pow,Matrix.zero_apply])
  intro w
  rw [← he]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : p a.val = 0 := congrArg (fun M => M 0 0) (hv a)
  rw [this,mul_zero]

theorem avoiding (s : Finset (Lattice d × Lattice d))
    (hs : ∀ u ∈ s, u.1 ≠ u.2) {f : Points d → ℂ} (hf : f ∈ functions d)
    (h : ∀ z, IsOfFinOrder z → (∀ u ∈ s, torusCharacter u.1 z ≠ torusCharacter u.2 z) →
      f z = 0) : ∀ z, f z = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact torsion hf (fun z hz => h z hz (by simp))
  | @insert u s _ ih =>
    let a := torusCharacter u.1
    let b := torusCharacter u.2
    have hn : u.1 ≠ u.2 := hs u (Finset.mem_insert_self _ _)
    have hm : a-b ∈ functions d := Submodule.sub_mem _ (Submodule.subset_span ⟨_,rfl⟩)
      (Submodule.subset_span ⟨_,rfl⟩)
    have hz : ∀ z, ((a-b)*f) z = 0 := by
      apply ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)) (laurent_mul hm hf)
      intro z ht he
      by_cases e : a z = b z
      · simp [e]
      have hv : f z = 0 := by
        apply h z ht
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hm
        · exact e
        exact he _ hm
      rw [Pi.mul_apply,hv,mul_zero]
    have sep : Separated (fun x y => (a-b) (x*y)) := by
      refine ⟨Bool,inferInstance,(fun i => if i then a else b),
        (fun i => if i then a else -b),fun x y => ?_⟩
      simp [a,b,torusCharacter,mul_zpow,Finset.prod_mul_distrib,sub_eq_add_neg]
    have hd := dense (a-b) sep (by
      by_contra! he
      exact hn (character_inj fun z => sub_eq_zero.mp (he z)))
    intro z
    have hsub : {x | (a-b) x ≠ 0} ⊆ {x | f x = 0} :=
      fun x hx => (mul_eq_zero.mp (hz x)).resolve_left hx
    exact closure_minimal hsub (isClosed_eq (continuous hf) continuous_const) (hd z)

theorem regular (c : TorusChart T) {f : Points c.rank → ℂ} (hf : f ∈ functions c.rank)
    (h : ∀ z, IsOfFinOrder (c.coord z).val →
      Subgroup.centralizer {(c.coord z).val} = Subgroup.centralizer (T : Set _) → f z = 0) :
    ∀ z, f z = 0 := by
  obtain ⟨s,hs⟩ := TorusCentralizer.regular_weights c
  apply avoiding s.offDiag (fun _ hu => (Finset.mem_offDiag.mp hu).2.2) hf
  intro z ht hz
  refine h z ((T.subtype.comp c.coord.toMonoidHom).isOfFinOrder ht) (hs z ?_)
  intro a ha b hb he
  exact by_contra fun hn => hz (a,b) (Finset.mem_offDiag.mpr ⟨ha,hb,hn⟩) he

end Langlands.Stabilization.StandardModel.RegularTorsion
