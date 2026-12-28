import Langlands.Stabilization.StandardModel.SliceLifts
import Mathlib.Algebra.Category.Grp.Injective

/-! # Prescribing torsion values on independent characters -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.Pinning

open Endoscopy.Parameter Coefficient TorusLattice WeylCoordinates

abbrev Roots := CommGroup.torsion ℂˣ

private theorem root {k : ℤ} (hk : k ≠ 0) (a : Roots) : ∃ b : Roots, b ^ k = a := by
  obtain ⟨x,hx⟩ := zpow_surjective hk a.val
  obtain ⟨m,hm,hp⟩ := ((CommGroup.mem_torsion _).mp a.property).exists_pow_eq_one
  have ht : IsOfFinOrder x := isOfFinOrder_iff_zpow_eq_one.mpr
    ⟨_,mul_ne_zero hk (Int.natCast_ne_zero_iff_pos.mpr hm),by rw [zpow_mul,hx,zpow_natCast,hp]⟩
  exact ⟨⟨x,ht⟩,Subtype.ext hx⟩

private abbrev divisible : DivisibleBy (Additive Roots) ℤ where
  div a k := if h : k = 0 then 0 else Additive.ofMul (root h a.toMul).choose
  div_zero _ := dite_eq_left rfl
  div_cancel := by
    intro k a hk
    rw [dite_eq_right hk]
    exact congrArg Additive.ofMul (root hk a.toMul).choose_spec

theorem prescribe {d : ℕ} {ι : Type} {v : ι → (Fin d → ℤ)}
    (hi : LinearIndependent ℤ v) (a : ι → Roots) :
    ∃ z : Fin d → ℂˣ, IsOfFinOrder z ∧ ∀ i, torusCharacter (v i) z = (a i).val.val := by
  let _ := divisible
  let u := Finsupp.linearCombination ℤ v
  let f := Finsupp.linearCombination ℤ (fun i => Additive.ofMul (a i))
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible (Additive Roots)).extension_property_addMonoidHom
    u.toAddMonoidHom hi f.toAddMonoidHom
  let p : Additive Roots →+ Additive ℂˣ := Roots.subtype.toAdditive
  obtain ⟨z,hz⟩ := evaluate_surjective (p.comp g)
  refine ⟨z,IsOfFinOrder.pi fun j => ?_,fun i => ?_⟩
  · have h := DFunLike.congr_fun hz (Pi.single j 1)
    rw [evaluate_single] at h
    change Additive.ofMul (z j) = Additive.ofMul (g (Pi.single j 1)).toMul.val at h
    rw [Additive.ofMul.injective h]
    exact (g _).toMul.property
  · have h := DFunLike.congr_fun hg (Finsupp.single i 1)
    change g (u (Finsupp.single i 1)) = f (Finsupp.single i 1) at h
    simp only [u,f,Finsupp.linearCombination_single,one_smul] at h
    rw [← evaluate_val,hz,AddMonoidHom.comp_apply,h]
    rfl

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s t : ComplexGL n}

theorem torsion_mul (Q : BasedTorus G) (hn : s ∈ Subgroup.normalizer (Q.T : Set _))
    (hs : IsOfFinOrder s) (ht : t ∈ Q.T) (hf : IsOfFinOrder t) : IsOfFinOrder (s*t) := by
  obtain ⟨k,hk,hp⟩ := hs.exists_pow_eq_one
  have h (j : ℕ) : ∃ y ∈ Q.T, IsOfFinOrder y ∧ (s*t)^j = s^j*y := by
    induction j with
    | zero => exact ⟨1,Q.T.one_mem,isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow _⟩,by simp⟩
    | succ j ih =>
      obtain ⟨y,hy,hy',he⟩ := ih
      have hm : s⁻¹*y*s ∈ Q.T := (Subgroup.mem_normalizer_iff.mp hn _).mpr
        (by simpa [mul_assoc] using hy)
      have hv : IsOfFinOrder (s⁻¹*y*s) := by
        obtain ⟨m,h,h'⟩ := hy'.exists_pow_eq_one
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,h,?_⟩
        rw [show s⁻¹*y*s = s⁻¹*y*s⁻¹⁻¹ by rw [inv_inv],conj_pow,h']; simp
      refine ⟨_,Q.T.mul_mem hm ht,(show Commute _ _ from commutes Q.chart hm ht).isOfFinOrder_mul hv hf,?_⟩
      rw [pow_succ,he,pow_succ]; group
  obtain ⟨y,_,hy,he⟩ := h k
  rw [hp,one_mul] at he
  exact IsOfFinOrder.of_pow (he.symm ▸ hy) hk.ne'

end Langlands.Stabilization.StandardModel.Pinning
