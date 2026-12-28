import Langlands.Stabilization.StandardModel.TorusLattice
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # A torsion point separating finitely many torus characters -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorsionSeparation

open TorusLattice
variable {d : ℕ}

private theorem separate (s : Finset (Fin d → ℤ)) :
    ∃ f : (Fin d → ℤ) →+ ℤ, Set.InjOn f s := by
  let p := Polynomial.ofFn (R := ℤ) d
  let pairs := s ×ˢ s
  let roots (u : (Fin d → ℤ) × (Fin d → ℤ)) := (p u.1 - p u.2).roots.toFinset
  obtain ⟨t,ht⟩ := (pairs.biUnion roots).exists_notMem
  let f : (Fin d → ℤ) →+ ℤ := (Polynomial.evalRingHom t).toAddMonoidHom.comp p.toAddMonoidHom
  refine ⟨f,?_⟩
  intro a ha b hb he
  by_contra h
  have hn : p a - p b ≠ 0 := sub_ne_zero.mpr ((Polynomial.injective_ofFn d).ne h)
  apply ht
  refine Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩
  change t ∈ (p a - p b).roots.toFinset
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hn, Polynomial.IsRoot, Polynomial.eval_sub]
  exact sub_eq_zero.mpr he

theorem exists_point (s : Finset (Fin d → ℤ)) :
    ∃ z : Fin d → ℂˣ, IsOfFinOrder z ∧ Set.InjOn (fun a => torusCharacter a z) s := by
  obtain ⟨f,hf⟩ := separate s
  let m (u : (Fin d → ℤ) × (Fin d → ℤ)) := (f u.1 - f u.2).natAbs
  let k := (s ×ˢ s).sup m + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨w,hw⟩ : ∃ w : ℂˣ, IsPrimitiveRoot w k :=
    ⟨_,(Complex.isPrimitiveRoot_exp k hk).isUnit_unit hk⟩
  let F : (Fin d → ℤ) →+ Additive ℂˣ :=
    { toFun a := Additive.ofMul (w ^ f a)
      map_zero' := by rw [map_zero,zpow_zero]; rfl
      map_add' := fun a b => by rw [map_add,zpow_add]; rfl }
  obtain ⟨z,hz⟩ := evaluate_surjective F
  have he (a) : (evaluate z a).toMul = w ^ f a := by rw [hz]; rfl
  refine ⟨z,isOfFinOrder_iff_pow_eq_one.mpr ⟨k,Nat.pos_of_ne_zero hk,?_⟩,?_⟩
  · funext i
    have hi : z i = w ^ f (Pi.single i 1) := by
      simpa only [evaluate_single] using! he (Pi.single i 1)
    rw [Pi.pow_apply,hi,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,hw.zpow_eq_one,one_zpow]
    rfl
  · intro a ha b hb hab
    apply hf ha hb
    change torusCharacter a z = torusCharacter b z at hab
    rw [← evaluate_val,← evaluate_val,he,he] at hab
    have hd : (k : ℤ) ∣ f a - f b := (hw.zpow_eq_one_iff_dvd _).mp (by
      rw [zpow_sub,Units.ext hab,mul_inv_cancel])
    by_contra hn
    have h := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hn)
    have hle : (f a - f b).natAbs < k :=
      Nat.lt_succ_of_le (Finset.le_sup (f := m)
        (show (a,b) ∈ s ×ˢ s from Finset.mem_product.mpr ⟨ha,hb⟩))
    exact hle.not_ge h

end Langlands.Stabilization.StandardModel.TorsionSeparation
