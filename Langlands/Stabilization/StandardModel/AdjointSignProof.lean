import Langlands.Stabilization.StandardModel.AdjointSign
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.NormNum

/-! # The determinant product on the parameter components -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Parameter Coefficient
universe u v f

private theorem det_preserve {m : ℕ} (U J : ComplexGL m)
    (h : U.val.transpose * J.val * U.val = J.val) : U.val.det ^ 2 = 1 := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
  apply mul_right_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero J)
  rw [one_mul, sq, mul_assoc, mul_comm U.val.det J.val.det, ← mul_assoc U.val.det J.val.det]
  exact e

private theorem det_symplectic {H : Type*} [Group H] {m : ℕ} {ρ : H →* ComplexGL m}
    (h : SymplecticCoordinates ρ) (s : H) : (ρ s).val.det = 1 := by
  obtain ⟨_, e, he⟩ := h
  rw [← Matrix.det_reindex_self e]
  exact SymplecticGroup.det_eq_one (he s)

namespace ParameterImage

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P}

private theorem fixed_tangent {s : ψ.centralizer} (hs : s ∈ ψ.scalars)
    {X} (hX : CurveTangent L.dual X) : s.val.val * X = X * s.val.val := by
  obtain ⟨a, _, ha⟩ := hX
  have comm (t : ℂ) : s.val.val * (a t).val.val = (a t).val.val * s.val.val := by
    have h : (a t).val * s.val = s.val * (a t).val :=
      congrArg Prod.fst (hs.2 ((a t).val, 1) (a t).property)
    exact congrArg Units.val h.symm
  ext i j
  have hd : HasDerivAt (fun t => (s.val.val * (a t).val.val) i j) ((s.val.val * X) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (ha k j).const_mul _
  have hd' : HasDerivAt (fun t => ((a t).val.val * s.val.val) i j) ((X * s.val.val) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (ha i k).mul_const _
  simp only [comm] at hd
  exact hd.unique hd'

namespace AdjointBasis

variable (A : ψ.AdjointBasis)

theorem fixed_action {s : ψ.centralizer} (hs : s ∈ ψ.scalars) (k : Fin A.count) :
    (A.factor k).lam s = 1 := by
  let j : Fin (A.factor k).m := ⟨0, (A.factor k).m.pos⟩
  let b : Fin (A.factor k).n := ⟨0, (A.factor k).n.pos⟩
  have hi : LinearIndependent ℂ (fun a => A.vec k (a,j,b)) := by
    apply A.independent.comp (fun a => ⟨k, (a,j,b)⟩)
    intro a c h
    simpa using h
  rw [← map_one (A.factor k).lam]
  apply Units.ext
  ext a i
  apply (Fintype.linearIndependent_iffₛ.mp hi (fun u => ((A.factor k).lam s).val u i)
    (fun u => ((A.factor k).lam 1).val u i) ?_ a)
  rw [← A.centralizer_action, ← A.centralizer_action,
    fixed_tangent hs (A.tangent k (i,j,b)), mul_assoc, Units.mul_inv]
  simp

theorem no_minus (h : ψ.Generic) (k : Fin A.count) : (A.factor k).nu (-1) ≠ -1 := by
  intro he
  let i : Fin (A.factor k).l := ⟨0, (A.factor k).l.pos⟩
  let j : Fin (A.factor k).m := ⟨0, (A.factor k).m.pos⟩
  let b : Fin (A.factor k).n := ⟨0, (A.factor k).n.pos⟩
  have hne : A.vec k (i,j,b) ≠ 0 := A.independent.ne_zero ⟨k, (i,j,b)⟩
  have e := A.parameter_action k 1 (-1) i j b
  rw [h (-1), he, map_one] at e
  have e' : A.vec k (i,j,b) = -A.vec k (i,j,b) := by
    simpa [Matrix.one_apply, ite_mul, mul_ite, ite_smul] using e
  apply hne
  ext u v
  exact CharZero.eq_neg_self_iff.mp (congrArg (fun X => X u v) e')

end AdjointBasis

namespace RootNumbers

variable {A : ψ.AdjointBasis} {F : Type f} [Field F] [NumberField F]
    (R : RootNumbers A F)

theorem reduced (s : ψ.centralizer) :
    R.value s = ∏ k ∈ R.minus, ((A.factor k).lam s).val.det := by
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro k hk hn
  rcases (A.factor k).forms (Finset.mem_filter.mp hk).2.1 with h | h
  · exact det_symplectic h.2 s
  · exact (hn (Finset.mem_filter.mpr ⟨hk, h.1⟩)).elim

theorem value_sq (s : ψ.centralizer) : R.value s ^ 2 = 1 := by
  rw [value, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro k hk
  rcases (A.factor k).forms (Finset.mem_filter.mp hk).2.1 with h | ⟨_, J, _, hJ⟩
  · rw [det_symplectic h.2, one_pow]
  · exact det_preserve _ J (hJ s)

theorem value_one : R.value 1 = 1 := by
  simp [value]

theorem value_mul (s t : ψ.centralizer) : R.value (s * t) = R.value s * R.value t := by
  simp [value, Matrix.det_mul, Finset.prod_mul_distrib]

theorem value_neutral {s : ψ.centralizer}
    (hs : s ∈ Subgroup.connectedComponentOfOne ψ.centralizer) : R.value s = 1 := by
  have hc : Continuous R.value := by
    apply continuous_finsetProd
    intro k _
    exact (Units.continuous_val.comp (A.factor k).continuousLam).matrix_det
  have hf : ({1, -1} : Set ℂ).Finite := Set.finite_insert.mpr (Set.finite_singleton _)
  have ht : Set.MapsTo R.value (connectedComponent (1 : ψ.centralizer)) ({1, -1} : Set ℂ) :=
    fun x _ => sq_eq_one_iff.mp (R.value_sq x)
  exact (isPreconnected_connectedComponent.constant_of_mapsTo hf.isDiscrete
    hc.continuousOn ht hs mem_connectedComponent).trans R.value_one

theorem value_fixed {s : ψ.centralizer} (hs : s ∈ ψ.scalars) : R.value s = 1 := by
  unfold value
  apply Finset.prod_eq_one
  intro k _
  rw [A.fixed_action hs k]
  simp

private theorem unit_ext {x y : ℤˣ} (h : ((x : ℤ) : ℂ) = ((y : ℤ) : ℂ)) : x = y :=
  Units.ext (Int.cast_injective h)

private def unitValue (s : ψ.centralizer) : ℤˣ := if R.value s = 1 then 1 else -1

private theorem cast_unitValue (s : ψ.centralizer) : ((R.unitValue s : ℤ) : ℂ) = R.value s := by
  rcases sq_eq_one_iff.mp (R.value_sq s) with h | h <;> norm_num [unitValue, h]

private def unitHom : ψ.centralizer →* ℤˣ where
  toFun := R.unitValue
  map_one' := by simp [unitValue, R.value_one]
  map_mul' s t := by
    apply unit_ext
    rw [Units.val_mul, Int.cast_mul, R.cast_unitValue, R.cast_unitValue, R.cast_unitValue,
      R.value_mul]

private theorem kernel_le : ψ.componentKernel ≤ R.unitHom.ker := by
  have h : ∀ s, R.value s = 1 → s ∈ R.unitHom.ker := by
    intro s hs
    change R.unitValue s = 1
    simp [unitValue, hs]
  exact sup_le (fun s hs => h s (R.value_neutral hs)) (fun s hs => h s (R.value_fixed hs))

/-- The sign character of the component quotient. -/
def epsilon : ψ.Components →* ℤˣ := QuotientGroup.lift _ R.unitHom R.kernel_le

theorem epsilon_proj (s : ψ.centralizer) : ((R.epsilon (ψ.proj s) : ℤ) : ℂ) = R.value s :=
  R.cast_unitValue s

theorem epsilon_unique (ε : ψ.Components →* ℤˣ)
    (hε : ∀ s, ((ε (ψ.proj s) : ℤ) : ℂ) = R.value s) : ε = R.epsilon := by
  ext s
  exact congrArg Units.val (unit_ext ((hε s).trans (R.epsilon_proj s).symm))

theorem minus_empty (h : ψ.Generic) : R.minus = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  exact A.no_minus h k (Finset.mem_filter.mp hk).2

theorem value_generic (h : ψ.Generic) (s : ψ.centralizer) : R.value s = 1 := by
  rw [R.reduced, R.minus_empty h, Finset.prod_empty]

theorem epsilon_generic (h : ψ.Generic) : R.epsilon = 1 := by
  symm
  apply R.epsilon_unique
  intro s
  simp [R.value_generic h]

end RootNumbers
end ParameterImage

theorem adjointSign : AdjointSignStatement.{u,v,f} := by
  intro W _ L P _ ψ A F _ _ R
  exact ⟨⟨R.epsilon, R.epsilon_proj, R.epsilon_unique⟩, R.reduced,
    fun h => ⟨R.minus_empty h, R.value_generic h⟩⟩

end Langlands.Stabilization.StandardModel
