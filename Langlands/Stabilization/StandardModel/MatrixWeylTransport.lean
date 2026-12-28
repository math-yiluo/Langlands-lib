import Langlands.Stabilization.StandardModel.MatrixWeylStatement
import Langlands.LinearAlgebra.IntegralClosedRootSetBase
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # Transporting integral root data to chart coordinates -/
noncomputable section
namespace Langlands.Stabilization.StandardModel.MatrixWeyl
open Endoscopy.Parameter Coefficient Langlands.LinearAlgebra DominantTriangular

variable {d : ℕ} {J M N : Type} [AddCommGroup M] [AddCommGroup N]
  (P : RootDatum J M N) (X : (Fin d → ℤ) ≃ₗ[ℤ] M)

abbrev dual : N ≃ₗ[ℤ] (Fin d → ℤ) :=
  (P.flip.toPerfPair.trans X.dualMap).trans (dotProductEquiv ℤ (Fin d)).symm

abbrev datum : RootDatum J (Fin d → ℤ) (Fin d → ℤ) :=
  P.map (Equiv.refl _) X.symm (dual P X)

theorem pairing (x y : Fin d → ℤ) :
    (datum P X).toLinearMap x y = ∑ i, x i * y i := by
  let Y := dual P X
  have h := congrArg (fun z => dotProductEquiv ℤ (Fin d) z x) (Y.apply_symm_apply y)
  change dotProductEquiv ℤ (Fin d) ((dotProductEquiv ℤ (Fin d)).symm
    (X.dualMap (P.flip.toPerfPair (Y.symm y)))) x = dotProduct y x at h
  rw [LinearEquiv.apply_symm_apply] at h
  change P.toLinearMap (X x) (Y.symm y) = dotProduct x y
  exact h.trans (dotProduct_comm _ _)

theorem reduced [P.IsReduced] : (datum P X).IsReduced := by
  constructor
  intro i j h
  have hn : ¬ LinearIndependent ℤ ![P.root i,P.root j] := by
    intro hi
    apply h
    have he : ![(datum P X).root i,(datum P X).root j] = X.symm ∘ ![P.root i,P.root j] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact hi.map' X.symm.toLinearMap (LinearMap.ker_eq_bot.mpr X.symm.injective)
  change X.symm (P.root i) = X.symm (P.root j) ∨ X.symm (P.root i) = -X.symm (P.root j)
  rcases RootPairing.IsReduced.eq_or_eq_neg i j hn with h | h
  · exact .inl (congrArg _ h)
  · exact .inr (by rw [h,map_neg])

theorem roots (x : Fin d → ℤ) :
    x ∈ Set.range (datum P X).root ↔ X x ∈ Set.range P.root := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,(X.apply_symm_apply _).symm⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,X.symm_apply_eq.mpr hj⟩

def conj : (M ≃ₗ[ℤ] M) →* ((Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) where
  toFun g := (X.trans g).trans X.symm
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

theorem conj_apply (g : M ≃ₗ[ℤ] M) (x) : conj X g x = X.symm (g (X x)) := rfl

theorem conj_injective : Function.Injective (conj X) := by
  intro g h e
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := X.surjective y
  exact X.symm.injective (DFunLike.congr_fun e x)

theorem conj_reflection (j : J) : conj X (P.reflection j) = (datum P X).reflection j := by
  apply LinearEquiv.ext
  intro x
  rw [conj_apply,RootPairing.reflection_apply,RootPairing.reflection_apply,map_sub,map_smul]
  have h : (datum P X).coroot' j x = P.coroot' j (X x) := by
    change P.toLinearMap (X x) ((dual P X).symm (dual P X (P.coroot j))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [h,LinearEquiv.symm_apply_apply]
  rfl

theorem map_weyl :
    (P.weylGroup.map (RootPairing.Equiv.weightHom P)).map (conj X) =
      reflectionGroup (datum P X) := by
  rw [← MonoidHom.domRestrict_range P.weylGroup (RootPairing.Equiv.weightHom P),
    RootPairing.range_weylGroup_weightHom,
    MonoidHom.map_closure,← Set.range_comp]
  exact congrArg (fun f => Subgroup.closure (Set.range f)) (funext (conj_reflection P X))

theorem positive {n : ℕ} {H : Subgroup (ComplexGL n)} (hc : neutral H = H)
    (B : BasedTorus H) [Finite J]
    (Q : RootDatum J (Fin B.chart.rank → ℤ) (Fin B.chart.rank → ℤ)) [Q.IsReduced]
    (hr : ∀ α, α ∈ Set.range Q.root ↔ IsRoot H B.chart α) :
    ∃ b : Q.Base, ∀ j, b.IsPos j ↔ Q.root j ∈ B.positive := by
  obtain ⟨v,hv,hpos⟩ := B.chamber
  rw [hc] at hv hpos
  let f (x : Fin B.chart.rank → ℤ) := ∑ k, (x k : ℝ) * v k
  have add (x y) : f (x+y) = f x + f y := by
    simp [f,add_mul,Finset.sum_add_distrib]
  have hroot (j) := (hr (Q.root j)).mp ⟨j,rfl⟩
  let Ψ := {j | 0 < f (Q.root j)}
  have hcl : ∀ a ∈ Ψ, ∀ c ∈ Ψ, ∀ j, Q.root j = Q.root a + Q.root c → j ∈ Ψ := by
    intro a ha c hc j hj
    change 0 < f (Q.root j)
    rw [hj,add]
    exact add_pos ha hc
  have hopp : ∀ a ∈ Ψ, ∀ c ∈ Ψ, Q.root a + Q.root c ≠ 0 := by
    intro a ha c hc he
    have h : 0 < f (Q.root a + Q.root c) := (add _ _).symm ▸ add_pos ha hc
    simp [he,f] at h
  obtain ⟨b,hb⟩ := exists_base_isPos_of_closed Q Ψ hcl hopp
  refine ⟨b,fun j => ?_⟩
  rw [hpos,and_iff_right (hroot j)]
  refine ⟨fun hj => ?_,hb j⟩
  rcases (hv _ (hroot j)).lt_or_gt with h | h
  · have hn : Q.reflectionPerm j j ∈ Ψ := by
      change 0 < f (Q.root (Q.reflectionPerm j j))
      rw [Q.root_reflectionPerm,Q.reflection_apply_self]
      simpa [f,Finset.sum_neg_distrib] using h
    exact ((RootPairing.Base.IsPos.neg_iff_not b j).mp (hb _ hn) hj).elim
  exact h

end Langlands.Stabilization.StandardModel.MatrixWeyl
