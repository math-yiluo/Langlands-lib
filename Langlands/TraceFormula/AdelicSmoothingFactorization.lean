import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.TraceFormula.AdelicFixedLevelSmoothing
import Langlands.TraceFormula.FiniteProductSmoothingPowers
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal

/-! # Local factors of an adelic smoothing weight -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Hecke

universe u v

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "A∞" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "A" => AdelicGroupPoints F G

variable {H : InfinitePlace F → Type v}
  [∀ w, Group (H w)] [∀ w, TopologicalSpace (H w)]
  (e : (w : InfinitePlace F) → InfinitePlaceGroupPoints F G w ≃ₜ* H w)

/-- The infinite adelic group in the supplied coordinates at each archimedean place. -/
def archimedeanTensorCoordinates : A∞ ≃ₜ* (∀ w, H w) :=
  (InfiniteAdelicGroupPoints.completions F G).trans
    { toMulEquiv := MulEquiv.piCongrRight fun w => (e w).toMulEquiv
      continuous_toFun := continuous_pi fun w => (e w).continuous.comp (continuous_apply w)
      continuous_invFun := continuous_pi fun w => (e w).symm.continuous.comp (continuous_apply w) }

omit [NumberField F] in
@[simp]
theorem archimedeanTensorCoordinates_apply (x : A∞) (w : InfinitePlace F) :
    archimedeanTensorCoordinates F G e x w = e w (InfiniteAdelicGroupPoints.atPlace F G w x) :=
  rfl

/-- The family of local factors from the archimedean and finite tests. -/
def adelicSmoothingLocalFactors (f : (w : InfinitePlace F) → H w → ℂ)
    (g : (v : FinitePlace F) → PlaceGroupPoints F G (.inr v) → ℂ) :
    (i : Place F) → PlaceGroupPoints F G i → ℂ
  | .inl w => fun x => f w (e w x)
  | .inr v => g v

variable [∀ w, IsTopologicalGroup (H w)] [∀ w, MeasurableSpace (H w)]
  (mLocal : (w : InfinitePlace F) → Measure (H w))
  (mInf : Measure (InfiniteAdelicGroupPoints F G))
  (f : (w : InfinitePlace F) → H w → ℂ)

/-- For a product Haar measure, the adelic smoothing power of an archimedean tensor
and a fixed finite tensor factors into the local archimedean powers and the original
finite tensor factors. -/
def AdelicSmoothingFactorizationStatement : Prop :=
  ∀ [LocallyOfFiniteType G.X.hom] [∀ w, T2Space (H w)]
    [∀ w, LocallyCompactSpace (H w)] [∀ w, SecondCountableTopology (H w)]
    [∀ w, BorelSpace (H w)] [∀ w, (mLocal w).IsHaarMeasure] [mInf.IsHaarMeasure],
  mInf.map (archimedeanTensorCoordinates F G e) = Measure.pi mLocal →
  (∀ w, Continuous (f w)) → (∀ w, HasCompactSupport (f w)) →
  let fInf : A∞ → ℂ := fun x => ∏ w, f w (archimedeanTensorCoordinates F G e x w)
  Continuous fInf ∧ HasCompactSupport fInf ∧
  ∀ (S : Finset (Place F)), (∀ w : InfinitePlace F, Sum.inl w ∈ S) →
    ∀ (U : (i : Place F) → Subgroup (PlaceGroupPoints F G i))
      (g : Af → ℂ) (gLoc : (v : FinitePlace F) → PlaceGroupPoints F G (.inr v) → ℂ),
      (∀ x : A, g (AdelicGroupPoints.finite F G x) =
        {y : A | ∀ v ∉ S.toRight, AdelicGroupPoints.atPlace F G (.inr v) y ∈ U (.inr v)}.indicator
          (fun y => ∏ v ∈ S.toRight, gLoc v (AdelicGroupPoints.atPlace F G (.inr v) y)) x) →
      ∀ k, IsAdelicFactorization F S
        (adelicSmoothingLocalFactors F G e
          (fun w => positiveConvolutionPower (mLocal w) (f w) k) gLoc)
        U (adelicSmoothingWeight F G mInf fInf g k)

theorem adelicSmoothingFactorization :
    AdelicSmoothingFactorizationStatement F G e mLocal mInf f := by
  intro _ _ _ _ _ _ _ hm hf hs fInf
  let E := archimedeanTensorCoordinates F G e
  have hTensor : HasCompactSupport (fun x : (w : InfinitePlace F) → H w => ∏ w, f w (x w)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun w => hs w)
    intro x hx
    exact Set.mem_univ_pi.mpr fun w =>
      subset_tsupport _ (fun hw => hx (Finset.prod_eq_zero (Finset.mem_univ w) hw))
  refine ⟨continuous_finsetProd _ (fun w _ => (hf w).comp ((continuous_apply w).comp E.continuous)),
    hTensor.comp_homeomorph E.toHomeomorph, ?_⟩
  intro S hS U g gLoc hg k x
  have hpow := finiteProductSmoothingPowers mLocal mInf E f hm hf hs k
  have hLeft : S.toLeft = Finset.univ := Finset.eq_univ_of_forall fun w => Finset.mem_toLeft.mpr (hS w)
  let V : Set A := {y | ∀ v ∉ S.toRight, AdelicGroupPoints.atPlace F G (.inr v) y ∈ U (.inr v)}
  have hV :
      {y : A | ∀ i ∉ S, AdelicGroupPoints.atPlace F G i y ∈ U i} = V := by
    ext y
    constructor
    · intro hy v hv
      exact hy (.inr v) (fun h => hv (Finset.mem_toRight.mpr h))
    · intro hy i hi
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v => exact hy v (fun h => hi (Finset.mem_toRight.mp h))
  dsimp only [fInf]
  rw [adelicSmoothingWeight, hpow, hg x, hV]
  by_cases hx : x ∈ V
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight, hLeft]
    congr 1
    apply Finset.prod_congr rfl
    intro w _
    change positiveConvolutionPower (mLocal w) (f w) k
        (E (AdelicGroupPoints.infinite F G x) w) =
      positiveConvolutionPower (mLocal w) (f w) k (e w (AdelicGroupPoints.atInfinitePlace F G w x))
    rw [AdelicGroupPoints.atInfinitePlace_eq_atPlace_infinite]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

end Langlands.TraceFormula
