import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.Global.Arithmetic.CyclicAlgebraHasseNorm
import Langlands.TraceFormula.GeneralLinearLocalGlobalNormStatement

/-! # The local-global norm implication for regular elliptic matrices -/

noncomputable section

universe u

namespace Langlands.TraceFormula

open BaseChange Global JacquetLanglands NumberField _root_.Polynomial
open scoped TensorProduct NumberField.LiesOver Global.AdelicFunctoriality.FiniteExtension

private theorem cyclicProduct_eq_norm {K T : Type*} [Field K] [CommRing T] [Algebra K T]
    {σ : T ≃ₐ[K] T} {l : ℕ} (hσ : IsCyclicAlgebra σ l) (x : T) :
    ((List.range l).map fun i => (σ ^ i) x).prod = algebraMap K T (Algebra.norm K x) := by
  rw [← hσ.prod_powers_eq_algebraMap_norm]
  have hrange : (List.finRange l).map (fun i : Fin l => (i : ℕ)) = List.range l := by simp
  rw [Finset.prod_range, Fin.prod_univ_def, ← hrange, List.map_map]
  rfl

private theorem normWitness_at_completion
    {K L A B C : Type u} [Field K] [Field L] [Field A] [Field B] [Field C]
    [Algebra K L] [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A C] [Algebra B C]
    [IsScalarTower K A C] [IsScalarTower K B C] [Algebra.FormallyUnramified K L]
    {σ : L ≃ₐ[K] L} {l n : ℕ} (hσ : IsCyclicAlgebra σ l) (γ : GeneralLinear n K)
    (hγ : IsRegularSemisimple γ) (a : B) (ha : aeval a γ.val.charpoly = 0)
    (hlocal : IsNorm (tensorFactorAut A σ) l (baseChange K A n γ)) :
    ∃ b : (C ⊗[B] (B ⊗[K] L))ˣ,
      Algebra.norm C (b : C ⊗[B] (B ⊗[K] L)) = algebraMap B C a := by
  let γA := baseChange K A n γ
  let q := γA.val.charpoly
  let D := AdjoinRoot q
  have heval : q.eval₂ (algebraMap A C) (algebraMap B C a) = 0 := by
    change (γ.val.map (algebraMap K A)).charpoly.eval₂ (algebraMap A C) (algebraMap B C a) = 0
    rw [Matrix.charpoly_map, eval₂_map, ← IsScalarTower.algebraMap_eq K A C, ← aeval_def]
    change aeval (IsScalarTower.toAlgHom K B C a) γ.val.charpoly = 0
    rw [aeval_algHom_apply, ha, map_zero]
  let g : D →ₐ[A] C := AdjoinRoot.liftAlgHom q (Algebra.ofId A C) (algebraMap B C a) heval
  let e := Algebra.TensorProduct.cancelBaseChange K A A C L
  let f : D ⊗[A] (A ⊗[K] L) →ₐ[A] C ⊗[K] L :=
    e.toAlgHom.comp (Algebra.TensorProduct.map g (AlgHom.id A (A ⊗[K] L)))
  let s := tensorFactorAut D (tensorFactorAut A σ)
  let t := tensorFactorAut C σ
  have hf (d : D) (x : A) (y : L) :
      f (d ⊗ₜ[A] (x ⊗ₜ[K] y)) = (x • g d) ⊗ₜ[K] y := by
    simp only [f, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, e, Algebra.TensorProduct.cancelBaseChange_tmul]
  have hcomm (z : D ⊗[A] (A ⊗[K] L)) : f (s z) = t (f z) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul d z =>
      change f (d ⊗ₜ[A] tensorFactorAut A σ z) = t (f (d ⊗ₜ[A] z))
      induction z using TensorProduct.inductionOn with
      | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]
      | tmul x y => simp only [tensorFactorAut_tmul, hf, t]
  have hpow (i : ℕ) (z : D ⊗[A] (A ⊗[K] L)) : f ((s ^ i) z) = (t ^ i) (f z) := by
    induction i generalizing z with
    | zero => rfl
    | succ i ih => rw [pow_succ s, pow_succ t, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hcomm]
  obtain ⟨b, hb⟩ :=
    (isNorm_iff_charpolyTensor_product (tensorFactorAut A σ) γA
      (hσ.scalarExtension A) hγ.baseChange).mp hlocal
  let bC := Units.map f.toMonoidHom b
  have hprod :
      ((List.range l).map fun i => (t ^ i) (bC : C ⊗[K] L)).prod =
        algebraMap C (C ⊗[K] L) (algebraMap B C a) := by
    calc
      _ = f (((List.range l).map fun i => (s ^ i) (b : D ⊗[A] (A ⊗[K] L))).prod) := by
        rw [map_list_prod, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun i _ => (hpow i b.val).symm)
      _ = f (AdjoinRoot.root q ⊗ₜ[A] (1 : A ⊗[K] L)) := congrArg f hb
      _ = _ := by
        rw [Algebra.TensorProduct.one_def, hf, one_smul]
        change (g (AdjoinRoot.root q)) ⊗ₜ[K] (1 : L) = (algebraMap B C a) ⊗ₜ[K] (1 : L)
        rw [show g (AdjoinRoot.root q) = algebraMap B C a from
          AdjoinRoot.liftAlgHom_root q _ _ _]
  have hC := hσ.scalarExtension C
  let : Nontrivial (C ⊗[K] L) := Module.nontrivial_of_finrank_pos (R := C) (hC.2.1 ▸ hC.pos)
  have hn : Algebra.norm C (bC : C ⊗[K] L) = algebraMap B C a :=
    (algebraMap C (C ⊗[K] L)).injective ((cyclicProduct_eq_norm hC (bC : C ⊗[K] L)).symm.trans hprod)
  let eB := Algebra.TensorProduct.cancelBaseChange K B C C L
  exact ⟨Units.map eB.symm.toMonoidHom bC, (Algebra.norm_eq_of_algEquiv eB.symm _).trans hn⟩

/-- A regular elliptic matrix that is a cyclic norm at each completion is a cyclic norm
over the number field. -/
theorem generalLinearLocalGlobalNorm : GeneralLinearLocalGlobalNormStatement.{u} := by
  intro K _ _ L _ _ _ _ σ l hσ n γ hγ hlocal
  let p := γ.val.charpoly
  let B := AdjoinRoot p
  let : Fact (Irreducible p) := ⟨hγ.2⟩
  let : Field B := inferInstanceAs (Field (AdjoinRoot p))
  let : Module.Finite K B := γ.val.charpoly_monic.finite_adjoinRoot
  let : NumberField B := NumberField.of_module_finite K B
  have hroot : aeval (AdjoinRoot.root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hroot_ne : AdjoinRoot.root p ≠ 0 := by
    intro h
    have hc : algebraMap K B (p.coeff 0) = 0 := by
      simpa only [h, aeval_def, eval₂_eq_eval_map, eval_zero_map, ← coeff_zero_eq_eval_zero,
        coeff_map] using hroot
    have hp : p.coeff 0 = 0 := (algebraMap K B).injective (hc.trans (map_zero _).symm)
    apply γ.det_ne_zero
    rw [Matrix.det_eq_sign_charpoly_coeff, show γ.val.charpoly.coeff 0 = 0 from hp, mul_zero]
  let a : Bˣ := Units.mk0 (AdjoinRoot.root p) hroot_ne
  let : Algebra.FormallyEtale K L := hσ.formallyEtale
  have hB := hσ.scalarExtension B
  obtain ⟨b, hb⟩ := exists_cyclicAlgebra_norm_eq hB a
    (fun w => by
      let v := ClassFieldTheory.Global.placeBelow K w
      let : w.asIdeal.LiesOver v.asIdeal := ClassFieldTheory.Global.liesOver_placeBelow K w
      exact normWitness_at_completion (A := v.adicCompletion K) (C := w.adicCompletion B)
        hσ γ hγ.1 (a : B) hroot (hlocal (Sum.inr v)))
    (fun w => by
      let v := w.comap (algebraMap K B)
      let : w.LiesOver v := ⟨rfl⟩
      let : IsScalarTower K B w.Completion := .of_algebraMap_eq fun x => by
        rw [IsScalarTower.algebraMap_apply K v.Completion w.Completion]
        exact ClassFieldTheory.Global.IdeleGaloisDescentProof.completionMap_algebraMap v w x
      exact normWitness_at_completion (A := v.Completion) (C := w.Completion)
        hσ γ hγ.1 (a : B) hroot (hlocal (Sum.inl v)))
  refine (isNorm_iff_charpolyTensor_product σ γ hσ hγ.1).mpr ⟨b, ?_⟩
  change ((List.range l).map fun i => (tensorFactorAut B σ ^ i) (b : B ⊗[K] L)).prod =
    algebraMap B (B ⊗[K] L) (a : B)
  rw [cyclicProduct_eq_norm hB, hb]

end Langlands.TraceFormula
