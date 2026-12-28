import Langlands.Stabilization.StandardModel.SliceLines
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Counting joint labels by the dimension of a weight space -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceSpectrum

open Endoscopy.Parameter Coefficient SigmaRecursion MatrixTangentLie TangentExp
open WeylDisplacement (point)
open RootParity (Points chi)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s : ComplexGL n}

theorem dimension_lines {I : Type} [Fintype I] (L : I → Submodule ℂ (Mat n))
    (hi : iSupIndep L) (hd : ∀ i, Module.finrank ℂ (L i) = 1) :
    Module.finrank ℂ ↥(iSup L) = Fintype.card I := by
  have hinj : Function.Injective (DirectSum.coeLinearMap L) := hi.dfinsupp_lsum_injective
  rw [← DirectSum.range_coeLinearMap,← (LinearEquiv.ofInjective _ hinj).finrank_eq,
    Module.finrank_directSum]
  simp [hd]

theorem adj_iff (g : ComplexGL n) (X : Mat n) (a : ℂ) :
    adj g X = a • X ↔ g.val * X = a • (X * g.val) := by
  constructor
  · intro h
    rw [← Matrix.smul_mul,← h,adj,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  · intro h
    rw [adj,h,Matrix.smul_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

theorem preserves (ha : Algebraic G) (hs : s ∈ G) (B : BasedTorus A)
    (hc : B.T ≤ Subgroup.centralizer {s}) (a : Fin B.chart.rank → ℤ) :
    ∀ X ∈ MatrixRootLine.weight ha.neutral B.chart a,
      conjugation s⁻¹ X ∈ MatrixRootLine.weight ha.neutral B.chart a := by
  rintro X ⟨ht,hw⟩
  have hn := ComponentFamily.norm (G.inv_mem hs)
  refine ⟨adj_mem ha.neutral (fun u => (Subgroup.mem_normalizer_iff.mp hn u).mp) ht,fun z => ?_⟩
  apply (adj_iff _ _ _).mp
  have he : Commute (B.chart.coord z).val s :=
    Subgroup.mem_centralizer_singleton_iff.mp (hc (B.chart.coord z).property)
  change adj _ (adj s⁻¹ X) = _ • adj s⁻¹ X
  rw [← adj_mul,he.inv_right.eq,adj_mul,WeylRestriction.adj_weight B hw z,adj_smul]

theorem joint_span (ha : Algebraic G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (B : BasedTorus A) (hc : B.T ≤ Subgroup.centralizer {s}) (a : Fin B.chart.rank → ℤ) :
    (⨆ l : ℂ, joint ha B s (a,l)) = MatrixRootLine.weight ha.neutral B.chart a := by
  let U := MatrixRootLine.weight ha.neutral B.chart a
  let f : Module.End ℂ U := (conjugation s⁻¹).restrict (preserves ha hs B hc a)
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  have hpow (i : ℕ) (X : U) : ((f^i) X).val = adj (s⁻¹^i) X.val := by
    induction i with
    | zero => simp [adj_one]
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,pow_succ',adj_mul,← ih]
      rfl
  have hk' : f^k = 1 := by
    ext X : 1
    exact Subtype.ext ((hpow k X).trans (by rw [inv_pow,hp,inv_one,adj_one]; rfl))
  have hsemi : f.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0)).squarefree
    simp [hk']
  have he (l : ℂ) : joint ha B s (a,l) = (f.eigenspace l).map U.subtype := by
    ext X
    rw [mem_joint,Submodule.mem_map]
    constructor
    · rintro ⟨hX,h⟩
      exact ⟨⟨X,hX⟩,Module.End.mem_eigenspace_iff.mpr (Subtype.ext h),rfl⟩
    · rintro ⟨Y,hY,rfl⟩
      exact ⟨Y.property,congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hY)⟩
  simp_rw [he]
  rw [← Submodule.map_iSup,hsemi.iSup_eigenspace_eq_top,Submodule.map_top,Submodule.range_subtype]

theorem joint_card (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (B : BasedTorus A) (hB : B.T = P.T)
    (a : Fin B.chart.rank → ℤ) (ha : positive G B a) :
    ((pairs G B s hf).filter fun p => p.1 = a).card =
      Module.finrank ℂ (MatrixRootLine.weight hr.1.neutral B.chart a) := by
  let S := (pairs G B s hf).filter fun p => p.1 = a
  let L (p : S) := joint hr.1 B s p.val
  have hp (p : S) : occurs G B s p.val := (mem.mp (Finset.mem_filter.mp p.property).1).1
  have hl (p : S) : Module.finrank ℂ (L p) = 1 := (joint_line hm hw hr hs hf P B hB (hp p)).2
  have hi : Function.Injective (fun p : S => p.val.2) := by
    intro p q e
    exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp p.property).2.trans
      (Finset.mem_filter.mp q.property).2.symm) e)
  have hind : iSupIndep L :=
    ((conjugation s⁻¹).eigenspaces_iSupIndep.comp hi).mono (fun _ => inf_le_right)
  have hc : B.T ≤ Subgroup.centralizer {s} :=
    hB.le.trans ((P.le.trans (neutral_le_self _)).trans inf_le_right)
  have hne : a ≠ 0 := by rintro rfl; simp [positive] at ha
  have hsup : iSup L = MatrixRootLine.weight hr.1.neutral B.chart a := by
    apply le_antisymm
    · apply iSup_le
      intro p
      have he : p.val.1 = a := (Finset.mem_filter.mp p.property).2
      exact inf_le_left.trans (by rw [he])
    · rw [← joint_span hr.1 hs hf B hc a]
      refine iSup_le fun l => ?_
      by_cases h : joint hr.1 B s (a,l) = ⊥
      · rw [h]; exact bot_le
      have ho := (occurs_iff hr.1 B s (a,l)).mpr ⟨hne,h⟩
      have hS : (a,l) ∈ S := Finset.mem_filter.mpr
        ⟨mem.mpr ⟨ho,(joint_line hm hw hr hs hf P B hB ho).1,ha⟩,rfl⟩
      exact le_iSup L ⟨_,hS⟩
  rw [← hsup,dimension_lines L hind hl,Fintype.card_coe]

end Langlands.Stabilization.StandardModel.SliceSpectrum
