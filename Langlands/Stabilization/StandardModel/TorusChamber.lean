import Langlands.Stabilization.StandardModel.WeylCoordinates
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Finite roots and chambers of a charted torus -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorusChamber

open Endoscopy.Parameter Coefficient WeylCoordinates

variable {n : ℕ} {T G : Subgroup (ComplexGL n)}

theorem finite_roots (H : Subgroup (ComplexGL n)) (c : TorusChart T) :
    Finite {a // IsRoot H c a} := by
  let I := {a // IsRoot H c a}
  let v : I → (Fin c.rank → ℂˣ) →* ℂ := fun a =>
    { toFun := torusCharacter a.val
      map_one' := by simp [torusCharacter]
      map_mul' x y := by simp [torusCharacter,mul_zpow,Finset.prod_mul_distrib] }
  have hi : Function.Injective v := fun _ _ h =>
    Subtype.ext (character_inj fun z => DFunLike.congr_fun h z)
  let w (u : Fin n × Fin n × Fin n × Fin n) (z : Fin c.rank → ℂˣ) :=
    (c.coord z).val.val u.1 u.2.1 * (c.coord z).val⁻¹.val u.2.2.1 u.2.2.2
  apply LinearIndependent.finite_of_le_span_finite _
    ((linearIndependent_monoidHom (Fin c.rank → ℂˣ) ℂ).comp v hi) (Set.range w)
  rintro _ ⟨a,rfl⟩
  obtain ⟨X,hx,_,he⟩ := a.property.2
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! hn
    exact hx (Matrix.ext hn)
  have h (z) : (c.coord z).val.val * X * (c.coord z).val⁻¹.val =
      torusCharacter a.val z • X := by
    rw [he,smul_mul_assoc,mul_assoc,Units.mul_inv,mul_one]
  have hv : torusCharacter a.val = (X i j)⁻¹ •
      ∑ k, ∑ l, X l k • w (i,l,k,j) := by
    funext z
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    have hz := congrArg (fun M => M i j) (h z)
    simp only [Matrix.mul_apply,Finset.sum_mul,Matrix.smul_apply,smul_eq_mul] at hz
    rw [mul_comm (X i j)⁻¹,← div_eq_mul_inv,eq_div_iff hij,← hz]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    unfold w
    ring
  change torusCharacter a.val ∈ Submodule.span ℂ (Set.range w)
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))

theorem chamber (H : Subgroup (ComplexGL n)) (c : TorusChart T) :
    ∃ v : Fin c.rank → ℝ, ∀ a, IsRoot H c a → (∑ i, (a i : ℝ) * v i) ≠ 0 := by
  let I := {a // IsRoot H c a}
  let _ := finite_roots H c
  let f (a : I) : Module.Dual ℝ (Fin c.rank → ℝ) :=
    ∑ i, (a.val i : ℝ) • LinearMap.proj i
  have he (a : I) (v) : f a v = ∑ i, (a.val i : ℝ) * v i := by
    simp [f,LinearMap.sum_apply]
  have hn (a : I) : ∃ x, f a x ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp a.property.1
    refine ⟨Pi.single i 1,?_⟩
    simpa [he,Pi.single_apply] using hi
  obtain ⟨v,hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hn
  exact ⟨v,fun a h => (he ⟨a,h⟩ v) ▸ hv ⟨a,h⟩⟩

theorem based (c : TorusChart T) (ht : T ≤ neutral G)
    (hm : ∀ U, T ≤ U → U ≤ neutral G → Nonempty (TorusChart U) → U = T) :
    ∃ P : BasedTorus G, P.T = T := by
  obtain ⟨v,hv⟩ := chamber (neutral G) c
  have h : Set.Finite {a | IsRoot (neutral G) c a} :=
    Set.finite_coe_iff.mp (finite_roots (neutral G) c)
  exact ⟨⟨T,c,ht,hm,h.toFinset.filter fun a => 0 < ∑ i, (a i : ℝ) * v i,
    ⟨v,hv,fun _ => by rw [Finset.mem_filter,h.mem_toFinset]; rfl⟩⟩,rfl⟩

end Langlands.Stabilization.StandardModel.TorusChamber
