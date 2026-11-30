import Langlands.Global.AdelicLocalInclusion
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal

/-! # Isolating one place in an adelic factorization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

set_option maxRecDepth 2000

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] (i : Place K)

local notation "P" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (atPlace K G i))

private theorem ofPlace_commute_ker (x : PlaceGroupPoints K G i) (z : P) :
    Commute (ofPlace K G i x) (z : AdelicGroupPoints K G) := by
  apply ext_atPlace K G
  intro j
  rw [map_mul, map_mul]
  by_cases hji : j = i
  · subst j
    rw [show atPlace K G i z = 1 from z.property, mul_one, one_mul]
  · rw [atPlace_ofPlace_of_ne K G i j hji, one_mul, mul_one]

private def removePlace (x : AdelicGroupPoints K G) : P :=
  ⟨(ofPlace K G i (atPlace K G i x))⁻¹ * x, by
    change atPlace K G i ((ofPlace K G i (atPlace K G i x))⁻¹ * x) = 1
    rw [map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel]⟩

/-- The full adelic group is the product of its group at one place and
the kernel of projection to that place. -/
def adelicPlaceDecomposition : (PlaceGroupPoints K G i × P) ≃ₜ* AdelicGroupPoints K G where
  toFun p := ofPlace K G i p.1 * (p.2 : AdelicGroupPoints K G)
  invFun x := (atPlace K G i x, removePlace K G i x)
  left_inv p := by
    have h : atPlace K G i (ofPlace K G i p.1 * (p.2 : AdelicGroupPoints K G)) = p.1 := by
      rw [map_mul, atPlace_ofPlace_same, show atPlace K G i p.2 = 1 from p.2.property, mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    change (ofPlace K G i (atPlace K G i (ofPlace K G i p.1 * ↑p.2)))⁻¹ *
      (ofPlace K G i p.1 * ↑p.2) = ↑p.2
    rw [h, inv_mul_cancel_left]
  right_inv x := by
    change ofPlace K G i (atPlace K G i x) * ((ofPlace K G i (atPlace K G i x))⁻¹ * x) = x
    exact mul_inv_cancel_left _ _
  map_mul' p q := by
    change ofPlace K G i (p.1 * q.1) * ((p.2 : AdelicGroupPoints K G) * q.2) =
      (ofPlace K G i p.1 * (p.2 : AdelicGroupPoints K G)) *
        (ofPlace K G i q.1 * (q.2 : AdelicGroupPoints K G))
    rw [map_mul]
    exact (ofPlace_commute_ker K G i q.1 p.2).mul_mul_mul_comm (ofPlace K G i p.1) q.2
  continuous_toFun := ((continuous_ofPlace K G i).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply (atPlace K G i).continuous.prodMk
    apply continuous_induced_rng.2
    exact (((continuous_ofPlace K G i).comp (atPlace K G i).continuous).inv.mul continuous_id)

@[simp] theorem adelicPlaceDecomposition_symm_fst (x : AdelicGroupPoints K G) :
    ((adelicPlaceDecomposition K G i).symm x).1 = atPlace K G i x := rfl

@[simp] theorem atPlace_adelicPlaceDecomposition (p : PlaceGroupPoints K G i × P) :
    atPlace K G i (adelicPlaceDecomposition K G i p) = p.1 :=
  congrArg Prod.fst ((adelicPlaceDecomposition K G i).symm_apply_apply p)

theorem atPlace_adelicPlaceDecomposition_of_ne (j : Place K) (hji : j ≠ i)
    (p : PlaceGroupPoints K G i × P) :
    atPlace K G j (adelicPlaceDecomposition K G i p) = atPlace K G j p.2 := by
  change atPlace K G j (ofPlace K G i p.1 * (p.2 : AdelicGroupPoints K G)) = _
  rw [map_mul, atPlace_ofPlace_of_ne K G i j hji, one_mul]

set_option maxHeartbeats 800000 in
/-- Under the decomposition, a restricted tensor product is the tensor of
its factor at the chosen place and a function on the remaining coordinates. -/
theorem exists_factorization_atPlace (S : Finset (Place K)) [Decidable (i ∈ S)]
    (fLocal : (j : Place K) → PlaceGroupPoints K G j → ℂ)
    (U : (j : Place K) → Subgroup (PlaceGroupPoints K G j))
    (f : AdelicGroupPoints K G → ℂ) (hf : IsAdelicFactorization K S fLocal U f) :
    ∃ g : P → ℂ, ∀ p : PlaceGroupPoints K G i × P,
      f (adelicPlaceDecomposition K G i p) =
        (if i ∈ S then fLocal i else (U i : Set (PlaceGroupPoints K G i)).indicator 1) p.1 * g p.2 := by
  classical
  let D := adelicPlaceDecomposition K G i
  let tail : Set (AdelicGroupPoints K G) := {x | ∀ j ∉ S, atPlace K G j x ∈ U j}
  let g : P → ℂ := fun z =>
    if ∀ j ∉ S, j ≠ i → atPlace K G j z ∈ U j then
      ∏ j ∈ S.erase i, fLocal j (atPlace K G j z)
    else 0
  refine ⟨g, fun p => ?_⟩
  have htail : D p ∈ tail ↔
      (i ∈ S ∨ p.1 ∈ U i) ∧ (∀ j ∉ S, j ≠ i → atPlace K G j p.2 ∈ U j) := by
    change (∀ j ∉ S, atPlace K G j (D p) ∈ U j) ↔ _
    constructor
    · intro h
      refine ⟨or_iff_not_imp_left.mpr (fun hi => ?_), fun j hj hji => ?_⟩
      · simpa only [D, atPlace_adelicPlaceDecomposition] using h i hi
      · simpa only [D, atPlace_adelicPlaceDecomposition_of_ne K G i j hji] using h j hj
    · rintro ⟨hfirst, hrest⟩ j hj
      by_cases hji : j = i
      · subst j
        simpa only [D, atPlace_adelicPlaceDecomposition] using hfirst.resolve_left hj
      · simpa only [D, atPlace_adelicPlaceDecomposition_of_ne K G i j hji] using hrest j hj hji
  have hprod :
      (∏ j ∈ S.erase i, fLocal j (atPlace K G j (D p))) =
        ∏ j ∈ S.erase i, fLocal j (atPlace K G j p.2) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [D, atPlace_adelicPlaceDecomposition_of_ne K G i j (Finset.mem_erase.mp hj).1]
  rw [hf]
  change tail.indicator (fun x => ∏ j ∈ S, fLocal j (atPlace K G j x)) (D p) = _
  by_cases hrest : ∀ j ∉ S, j ≠ i → atPlace K G j p.2 ∈ U j
  · have hg : g p.2 = ∏ j ∈ S.erase i, fLocal j (atPlace K G j p.2) := ite_eq_left hrest
    rw [hg]
    by_cases hi : i ∈ S
    · rw [Set.indicator_of_mem (htail.mpr ⟨Or.inl hi, hrest⟩), ite_eq_left hi,
        ← Finset.mul_prod_erase _ _ hi, hprod]
      simp only [D, atPlace_adelicPlaceDecomposition]
    · rw [ite_eq_right hi]
      by_cases hp : p.1 ∈ (U i : Set (PlaceGroupPoints K G i))
      · rw [Set.indicator_of_mem (htail.mpr ⟨Or.inr hp, hrest⟩),
          Set.indicator_of_mem hp, Pi.one_apply, one_mul, ← hprod,
          Finset.erase_eq_of_notMem hi]
      · have hnot : D p ∉ tail := fun h => hp ((htail.mp h).1.resolve_left hi)
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp, zero_mul]
  · have hnot : D p ∉ tail := fun h => hrest (htail.mp h).2
    rw [Set.indicator_of_notMem hnot, show g p.2 = 0 from ite_eq_right hrest, mul_zero]

end Langlands.TraceFormula
