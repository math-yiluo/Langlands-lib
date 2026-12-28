import Langlands.Stabilization.StandardModel.TraceRadical
import Mathlib.Algebra.Lie.LieTheorem

/-! A commutator with a solvable ideal acts nilpotently. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SolvableAction

open LieModule LieSubmodule LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
  (I : LieIdeal ℂ L) [LieAlgebra.IsSolvable I]
  (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [LieRingModule L V] [LieModule ℂ L V]

def commutators (I : LieIdeal ℂ L) : LieIdeal ℂ L := ⁅(⊤ : LieIdeal ℂ L),I⁆

theorem killed [Nontrivial V] : ∃ N : LieSubmodule ℂ L V, Nontrivial N ∧
    ∀ x ∈ commutators I, ∀ v ∈ N, ⁅x,v⁆ = 0 := by
  obtain ⟨χ,hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ I V
  let N : LieSubmodule ℂ L V := weightSpaceOfIsLieTower ℂ V χ
  have he (v : V) (hv : v ∈ N) (y : L) (hy : y ∈ I) : ⁅y,v⁆ = χ ⟨y,hy⟩ • v := by
    have h : ∀ z : I, ⁅z,v⁆ = χ z • v := (mem_weightSpace χ v).mp hv
    exact h ⟨y,hy⟩
  have hl : commutators I ≤ (toEnd ℂ L N).ker := by
    apply (lie_le_iff _ _ _).mpr
    intro x _ y hy
    apply LieHom.mem_ker.mpr
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ⁅⁅x,y⁆,v.val⁆ = 0
    rw [lie_lie,he v.val v.property y hy,he _ (N.lie_mem v.property) y hy,lie_smul,sub_self]
  refine ⟨N,hχ,fun x hx v hv => ?_⟩
  have h := DFunLike.congr_fun (LieHom.mem_ker.mp (hl hx)) (⟨v,hv⟩ : N)
  exact congrArg Subtype.val h

theorem nil_aux (d : ℕ) (x : L) (hx : x ∈ commutators I) (hd : Module.finrank ℂ V < d) :
    _root_.IsNilpotent (toEnd ℂ L V x) := by
  induction d generalizing V with
  | zero => omega
  | succ d ih =>
    cases subsingleton_or_nontrivial V with
    | inl h => exact ⟨1,Subsingleton.elim _ _⟩
    | inr h =>
      obtain ⟨N,hN,hk⟩ := killed I V
      let q := LieSubmodule.Quotient.mk' N
      have hq : Function.Surjective q := LieSubmodule.Quotient.surjective_mk' N
      have : Module.Finite ℂ (V ⧸ N) := Module.Finite.of_surjective q.toLinearMap hq
      have hl : Module.finrank ℂ (V ⧸ N) < d := by
        have he : Module.finrank ℂ (V ⧸ N) + Module.finrank ℂ N = Module.finrank ℂ V :=
          N.toSubmodule.finrank_quotient_add_finrank
        have hp : 0 < Module.finrank ℂ N := Module.finrank_pos
        omega
      obtain ⟨k,hk'⟩ := ih (V ⧸ N) hl
      have he (i : ℕ) (v : V) : q ((toEnd ℂ L V x ^ i) v) = (toEnd ℂ L (V ⧸ N) x ^ i) (q v) := by
        induction i with
        | zero => simp
        | succ i hi =>
          rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,
            toEnd_apply_apply,toEnd_apply_apply,LieModuleHom.map_lie,hi]
      refine ⟨k+1,LinearMap.ext fun v => ?_⟩
      rw [pow_succ',Module.End.mul_apply,toEnd_apply_apply]
      apply hk x hx
      apply (LieSubmodule.Quotient.mk_eq_zero N).mp
      change q _ = 0
      rw [he,hk']
      rfl

theorem nil : LieModule.IsNilpotent (commutators I) V := by
  apply (LieModule.isNilpotent_iff_forall' (R := ℂ)).mpr
  exact fun x => nil_aux I V _ x.val x.property (Nat.lt_succ_self _)

end Langlands.Stabilization.StandardModel.SolvableAction
