import Langlands.TraceFormula.AdelicSmoothingFactorization
import Langlands.TraceFormula.AdelicFactorizationGeometry

/-! # Factorization and compact-box support for adelic smoothing weights -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]

local notation "H" => AdelicGroupPoints K G
local notation "Hf" => FiniteAdelicGroupPoints K G
local notation "Hi" => InfiniteAdelicGroupPoints K G

/-- A finite tensor formula and a factorization of the archimedean
smoothing power give the full adelic tensor formula. -/
theorem adelicSmoothingWeight_factorization_of_product
    (s : Finset (FinitePlace K))
    (U : (i : Place K) → Subgroup (PlaceGroupPoints K G i))
    (loc : (i : Place K) → PlaceGroupPoints K G i → ℂ)
    (mInf : Measure Hi) (a : Hi → ℂ) (b : Hf → ℂ) (k : ℕ)
    (hArch : ∀ x : H, positiveConvolutionPower mInf a k (infinite K G x) =
      ∏ w : InfinitePlace K, loc (.inl w) (atPlace K G (.inl w) x))
    (hFinite : ∀ x : H, b (finite K G x) =
      {z : H | ∀ w ∉ s, atPlace K G (.inr w) z ∈ U (.inr w)}.indicator
        (fun z => ∏ w ∈ s, loc (.inr w) (atPlace K G (.inr w) z)) x) :
    IsAdelicFactorization K (Finset.univ.disjSum s) loc U
      (adelicSmoothingWeight K G mInf a b k) := by
  classical
  intro x
  let C : Set H := {z | ∀ w ∉ s, atPlace K G (.inr w) z ∈ U (.inr w)}
  have hC : {z : H | ∀ i ∉ (Finset.univ : Finset (InfinitePlace K)).disjSum s,
      atPlace K G i z ∈ U i} = C := by
    ext z
    constructor
    · intro hz w hw
      exact hz (.inr w) (fun h => hw (Finset.inr_mem_disjSum.mp h))
    · intro hz i hi
      cases i with
      | inl w => exact (hi (Finset.inl_mem_disjSum.mpr (Finset.mem_univ w))).elim
      | inr w => exact hz w (fun h => hi (Finset.inr_mem_disjSum.mpr h))
  rw [adelicSmoothingWeight, hArch x, hFinite x, hC]
  by_cases hx : x ∈ C
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Finset.prod_disjSum]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- A support point of a factorizable test lies in its finite-place box
whenever the retained finite factors have support in the prescribed sets.
The archimedean bound can be checked directly on the smoothing weight. -/
theorem IsAdelicFactorization.support_subset_of_finiteBounds
    {s : Finset (FinitePlace K)}
    {U : (i : Place K) → Subgroup (PlaceGroupPoints K G i)}
    {loc : (i : Place K) → PlaceGroupPoints K G i → ℂ}
    {f : H → ℂ}
    (h : IsAdelicFactorization K (Finset.univ.disjSum s) loc U f)
    (C : Set Hi) (sets : (v : FinitePlace K) → Set (PlaceGroupPoints K G (.inr v)))
    (hInf : ∀ x ∈ Function.support f, infinite K G x ∈ C)
    (hLoc : ∀ v ∈ s, tsupport (loc (.inr v)) ⊆ sets v) :
    Function.support f ⊆ {x | infinite K G x ∈ C ∧
      (∀ v ∉ s, atPlace K G (.inr v) x ∈ U (.inr v)) ∧
      ∀ v ∈ s, atPlace K G (.inr v) x ∈ sets v} := by
  intro x hx
  refine ⟨hInf x hx, ?_, fun v hv => hLoc v hv ?_⟩
  · have hout : ∀ i ∉ (Finset.univ : Finset (InfinitePlace K)).disjSum s,
        atPlace K G i x ∈ U i := by
      by_contra hn
      have hNot : x ∉ {y : H | ∀ i ∉ (Finset.univ : Finset (InfinitePlace K)).disjSum s,
          atPlace K G i y ∈ U i} := hn
      exact hx ((h x).trans (Set.indicator_of_notMem hNot _))
    exact fun v hv => hout (.inr v) (fun hMem => hv (Finset.inr_mem_disjSum.mp hMem))
  · exact h.tsupport_atPlace K G (Finset.inr_mem_disjSum.mpr hv) (subset_tsupport f hx)

/-- When only a retained finite factor is conjugated, the two full tensors
are related by the same conjugation at that finite place. -/
theorem IsAdelicFactorization.eq_conjugate_of_atFinitePlace
    [DecidableEq (Place K)] {s : Finset (Place K)}
    {U : (i : Place K) → Subgroup (PlaceGroupPoints K G i)}
    {loc loc' : (i : Place K) → PlaceGroupPoints K G i → ℂ}
    {f f' : H → ℂ}
    (h : IsAdelicFactorization K s loc U f) (h' : IsAdelicFactorization K s loc' U f')
    (v : FinitePlace K) (hv : (Sum.inr v : Place K) ∈ s)
    (a : PlaceGroupPoints K G (.inr v))
    (hLocal : loc' (.inr v) = fun y => loc (.inr v) (a * y * a⁻¹))
    (hAway : ∀ i ∈ s, i ≠ .inr v → loc' i = loc i) :
    let z := finitePlacePointInclusion K G v a
    f' = fun x => f (z * x * z⁻¹) := by
  intro z
  have hf := h.conjugate_atFinitePlace K G hv a
  dsimp only at hf
  funext x
  have hFx := hf x
  dsimp only at hFx
  dsimp only [z]
  rw [h' x, hFx]
  congr 1
  funext y
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hi' : i = .inr v
  · subst i
    rw [hLocal, Function.update_self]
  · rw [hAway i hi hi', Function.update_of_ne hi']

/-- The adelic smoothing weight of an archimedean function `a` and a finite
function `b` is a restricted tensor over all infinite places and the finite
places of `s`, when the archimedean convolution power is the product of the
factors at the infinite places and `b` is the restricted tensor of the
factors at the places of `s`. -/
def AdelicSmoothingTensorFactorizationStatement : Prop :=
  ∀ (s : Finset (FinitePlace K))
    (U : (i : Place K) → Subgroup (PlaceGroupPoints K G i))
    (loc : (i : Place K) → PlaceGroupPoints K G i → ℂ)
    (mInf : Measure Hi) (a : Hi → ℂ) (b : Hf → ℂ) (k : ℕ),
    (∀ x : H, positiveConvolutionPower mInf a k (infinite K G x) =
      ∏ w : InfinitePlace K, loc (.inl w) (atPlace K G (.inl w) x)) →
    (∀ x : H, b (finite K G x) =
      {z : H | ∀ w ∉ s, atPlace K G (.inr w) z ∈ U (.inr w)}.indicator
        (fun z => ∏ w ∈ s, loc (.inr w) (atPlace K G (.inr w) z)) x) →
    IsAdelicFactorization K (Finset.univ.disjSum s) loc U
      (adelicSmoothingWeight K G mInf a b k)

theorem adelicSmoothingTensorFactorization :
    AdelicSmoothingTensorFactorizationStatement K G :=
  fun s U loc mInf a b k hArch hFinite =>
    adelicSmoothingWeight_factorization_of_product K G s U loc mInf a b k hArch hFinite

end Langlands.TraceFormula
