import Langlands.TraceFormula.LocalIntegralProduct
import Langlands.Global.AdelicSpaceLocalFields

/-! # Split local coordinates and the actual upper places -/

noncomputable section

universe u

open scoped BigOperators NumberField

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped FiniteExtension

private theorem algHom_splitPi_eval {F E : Type u} [Field F] [Field E] [Algebra F E]
    (l : ℕ) (f : (Fin l → F) →ₐ[F] E) :
    ∃ i : Fin l, ∀ x, f x = algebraMap F E (x i) := by
  classical
  have hsum : (∑ i : Fin l, Pi.single i (1 : F)) = (1 : Fin l → F) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp
  obtain ⟨i, hi⟩ : ∃ i : Fin l, f (Pi.single i (1 : F)) ≠ 0 := by
    by_contra! h
    have h' := congrArg f hsum
    rw [map_sum, map_one, Finset.sum_eq_zero fun j _ => h j] at h'
    exact zero_ne_one h'
  let p : Fin l → F := Pi.single i 1
  have hprod (x : Fin l → F) : p * x = p * algebraMap F (Fin l → F) (x i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [p]
    · simp [p, Pi.single_eq_of_ne hj]
  refine ⟨i, fun x => mul_left_cancel₀ hi ?_⟩
  rw [← map_mul, ← f.commutes (x i), ← map_mul, hprod]

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] (v : FinitePlace K)

local notation "Kᵥ" => v.adicCompletion K
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "V" => FinitePlacesAbove L v

private local instance : Algebra Kᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)

/-- Any split coordinate system on the actual local tensor algebra labels the upper places.
Each coordinate map is the corresponding canonical completion embedding. -/
def SplitUpperPlaceCoordinatesStatement : Prop :=
  ∀ (l : ℕ) (split : Eᵥ ≃ₐ[Kᵥ] (Fin l → Kᵥ)),
    ∃ (index : V ≃ Fin l) (completion : ∀ q : V, Kᵥ ≃ₐ[Kᵥ] q.1.adicCompletion L),
      (∀ q x, completion q x = FiniteExtension.completionMap v q.1 x) ∧
      (∀ q, Continuous (completion q) ∧ Continuous (completion q).symm) ∧
      ∀ (x : Eᵥ) q, finiteTensorMap (L := L) v x q = completion q (split x (index q))

theorem splitUpperPlaceCoordinates : SplitUpperPlaceCoordinatesStatement K L v := by
  classical
  intro l split
  let c₀ : Eᵥ ≃ₐ[Kᵥ] (q : V) → q.1.adicCompletion L :=
    AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison K L).1 v)
  let c := split.symm.trans c₀
  have h (q : V) : ∃ i : Fin l, ∀ y : Fin l → Kᵥ,
      c y q = algebraMap Kᵥ (q.1.adicCompletion L) (y i) := by
    let f := (Pi.evalAlgHom Kᵥ (fun q : V => q.1.adicCompletion L) q).comp c.toAlgHom
    exact algHom_splitPi_eval l f
  choose label hlabel using h
  have hinj : Function.Injective label := by
    intro q r he
    by_contra hqr
    obtain ⟨x, hx⟩ := c.surjective (Pi.single q (1 : q.1.adicCompletion L))
    have hq := congrFun hx q
    rw [hlabel, Pi.single_eq_same] at hq
    have hxq : x (label q) = 1 := (algebraMap Kᵥ (q.1.adicCompletion L)).injective
      (hq.trans (map_one _).symm)
    have hr := congrFun hx r
    rw [hlabel, Pi.single_eq_of_ne (Ne.symm hqr), ← he, hxq, map_one] at hr
    exact one_ne_zero hr
  have hsurj : Function.Surjective label := by
    intro i
    by_contra! hi
    let x : Fin l → Kᵥ := Pi.single i 1
    have hx : c x = c 0 := by
      funext q
      rw [hlabel, map_zero]
      have hx0 : x (label q) = 0 := Pi.single_eq_of_ne (M := fun _ : Fin l => Kᵥ) (hi q) 1
      rw [hx0, map_zero]
      rfl
    have hzero := congrFun (c.injective hx) i
    have hxi : x i = 1 := Pi.single_eq_same _ _
    rw [hxi] at hzero
    exact one_ne_zero hzero
  have hCompletion (q : V) : Function.Surjective (algebraMap Kᵥ (q.1.adicCompletion L)) := by
    intro y
    obtain ⟨x, hx⟩ := c.surjective (Pi.single q y)
    refine ⟨x (label q), ?_⟩
    have hq := congrFun hx q
    rwa [hlabel, Pi.single_eq_same] at hq
  let e (q : V) : Kᵥ ≃ₐ[Kᵥ] q.1.adicCompletion L :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨(algebraMap Kᵥ (q.1.adicCompletion L)).injective,
      hCompletion q⟩
  refine ⟨Equiv.ofBijective label ⟨hinj, hsurj⟩, e, fun q x => rfl, ?_, ?_⟩
  · intro q
    refine ⟨FiniteExtension.continuous_completionMap v q.1, ?_⟩
    let : NontriviallyNormedField Kᵥ := AdelicSpaceLocalFields.normedField (𝓞 K) K v
    let : FiniteDimensional Kᵥ (q.1.adicCompletion L) := FiniteExtension.local_finite v q.1
    let : ContinuousSMul Kᵥ (q.1.adicCompletion L) :=
      continuousSMul_of_algebraMap _ _ (FiniteExtension.continuous_completionMap v q.1)
    exact (e q).symm.toLinearMap.continuous_of_finiteDimensional
  · intro x q
    have hq := hlabel q (split x)
    change c₀ (split.symm (split x)) q = _ at hq
    exact (congrArg (fun z : Eᵥ => c₀ z q) (split.symm_apply_apply x).symm).trans hq

end Langlands.TraceFormula
