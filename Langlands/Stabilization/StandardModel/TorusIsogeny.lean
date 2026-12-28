import Langlands.Stabilization.StandardModel.TorusLattice
import Langlands.Stabilization.StandardModel.WeylCoordinates
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Integral character lattices of isogenous tori -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open TorusLattice WeylCoordinates

structure TorusIsogeny (d e : ℕ) where
  points : (Fin d → ℂˣ) →* (Fin e → ℂˣ)
  onto : Function.Surjective points
  finite : Finite points.ker
  lattice : (Fin e → ℤ) →ₗ[ℤ] (Fin d → ℤ)
  pairing : ∀ a z, torusCharacter (lattice a) z = torusCharacter a (points z)

namespace TorusIsogeny

variable {d e : ℕ} (F : TorusIsogeny d e)

theorem inj : Function.Injective F.lattice := by
  intro x y h
  apply character_inj
  intro z
  obtain ⟨u,rfl⟩ := F.onto z
  rw [← F.pairing,← F.pairing,h]

theorem torsion (f : (Fin d → ℂˣ) →* (Fin e → ℂˣ)) [Finite f.ker] : d ≤ e := by
  let k := Nat.card f.ker
  have hk : 0 < k := Nat.card_pos
  let r := k + 1
  have hr : 1 < r := Nat.succ_lt_succ hk
  let _ : NeZero r := ⟨by omega⟩
  let val (x : Fin d → rootsOfUnity r ℂ) := fun i => (x i).val
  have hv (x) : val x ^ r = 1 :=
    funext fun i => (mem_rootsOfUnity _ _).mp (x i).property
  let g (x : Fin d → rootsOfUnity r ℂ) (i : Fin e) : rootsOfUnity r ℂ :=
    ⟨f (val x) i,(mem_rootsOfUnity _ _).mpr (congrFun
      (show f (val x) ^ r = 1 by rw [← map_pow,hv,map_one]) i)⟩
  have hi : Function.Injective g := by
    intro x y h
    have hf : f (val x) = f (val y) :=
      funext fun i => congrArg Subtype.val (congrFun h i)
    let z : f.ker := ⟨val x / val y,by rw [MonoidHom.mem_ker,map_div,hf,div_self']⟩
    have hz : z.val ^ k = 1 :=
      congrArg (fun t : f.ker => t.val) (pow_card_eq_one' (x := z))
    have hz' : z.val ^ (k+1) = 1 := by
      change (val x / val y) ^ r = 1
      rw [div_pow,hv,hv,div_self']
    rw [pow_succ,hz,one_mul] at hz'
    exact funext fun i => Subtype.ext (congrFun (div_eq_one.mp hz') i)
  have h := Nat.card_le_card_of_injective g hi
  rw [Nat.card_fun,Nat.card_fun,Complex.card_rootsOfUnity,Nat.card_fin,Nat.card_fin] at h
  exact (Nat.pow_le_pow_iff_right hr).mp h

include F in
theorem ranks : d = e := by
  let _ := F.finite
  refine le_antisymm (torsion F.points) ?_
  simpa using LinearMap.finrank_le_finrank_of_injective F.inj

private theorem det_ne {M : Matrix (Fin d) (Fin d) ℤ} (h : Function.Injective M.mulVec) :
    M.det ≠ 0 := by
  intro hn
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hn
  exact hv (h (by rw [he,Matrix.mulVec_zero]))

theorem nonsingular (f : TorusIsogeny d d) : LinearMap.det f.lattice ≠ 0 := by
  rw [← LinearMap.det_toMatrix']
  apply det_ne
  change Function.Injective (Matrix.toLin' (LinearMap.toMatrix' f.lattice))
  rw [Matrix.toLin'_toMatrix']
  exact f.inj

theorem finite_quotient : Finite ((Fin d → ℤ) ⧸ (LinearMap.range F.lattice).toAddSubgroup) := by
  have he := F.ranks
  subst e
  have hc : (LinearMap.det F.lattice).natAbs =
      Nat.card ((Fin d → ℤ) ⧸ (LinearMap.range F.lattice).toAddSubgroup) :=
    Submodule.natAbs_det_equiv (LinearMap.range F.lattice)
      (LinearEquiv.ofInjective F.lattice F.inj)
  apply Nat.finite_of_card_ne_zero
  rw [← hc]
  exact Int.natAbs_ne_zero.mpr F.nonsingular

theorem descend (a : Fin d → ℤ) (ha : ∀ z, F.points z = 1 → torusCharacter a z = 1) :
    ∃ b, F.lattice b = a := by
  let N := (LinearMap.range F.lattice).toAddSubgroup
  let L := (Fin d → ℤ) ⧸ N
  let π := QuotientAddGroup.mk' N
  let _ : Finite L := F.finite_quotient
  by_contra h
  have hn : Multiplicative.ofAdd (π a) ≠ (1 : Multiplicative L) := by
    intro hz
    exact h ((QuotientAddGroup.eq_zero_iff _).mp (show π a = 0 from hz))
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (Multiplicative L) ℂ hn
  let g : L →+ Additive ℂˣ := AddMonoidHom.toMultiplicativeLeft.symm χ
  obtain ⟨z,hz⟩ := evaluate_surjective (g.comp π)
  have hv (b) : evaluate z (F.lattice b) = 0 := by
    rw [hz,AddMonoidHom.comp_apply,show π (F.lattice b) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr (show F.lattice b ∈ N from ⟨b,rfl⟩),map_zero]
  have hp : F.points z = 1 := by
    funext i
    apply Units.ext
    change ((Additive.ofMul (F.points z i)).toMul : ℂ) = (1 : ℂˣ).val
    rw [← evaluate_single,evaluate_val,← F.pairing,← evaluate_val,hv]
    rfl
  apply hχ
  change (g (π a)).toMul = 1
  rw [← AddMonoidHom.comp_apply,← hz]
  exact Units.ext ((evaluate_val z a).trans (ha z hp))

theorem det_equal {M : Matrix (Fin d) (Fin d) ℤ} {N : Matrix (Fin e) (Fin e) ℤ}
    (h : ∀ a, M.mulVec (F.lattice a) = F.lattice (N.mulVec a)) :
    (M - 1).det = (N - 1).det := by
  have he := F.ranks
  subst e
  have hm : Matrix.toLin' (M - 1) ∘ₗ F.lattice = F.lattice ∘ₗ Matrix.toLin' (N - 1) := by
    apply LinearMap.ext
    intro a
    change (M - 1).mulVec (F.lattice a) = F.lattice ((N - 1).mulVec a)
    rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.one_mulVec,map_sub,h]
  have hd := congrArg LinearMap.det hm
  rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_toLin',LinearMap.det_toLin',
    mul_comm (LinearMap.det F.lattice)] at hd
  exact mul_right_cancel₀ F.nonsingular hd

end TorusIsogeny
end Langlands.Stabilization.StandardModel
