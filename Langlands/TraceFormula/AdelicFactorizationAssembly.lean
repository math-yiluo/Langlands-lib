import Langlands.TraceFormula.BaseChangeGlobalizationTensor
import Batteries.Tactic.OpenPrivate

/-! # Assembling local factors at an adelic level -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj CompactlySupported NumberField.LiesOver

namespace Langlands.TraceFormula

open GlobalizationTensor

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 1800000

open private isAdelicFactorization_assembly from Langlands.TraceFormula.BaseChangeGlobalizationTensor

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) (s : Finset (FinitePlace F))
  (U : (i : Place F) → Subgroup (PlaceGroupPoints F G i))

/-- Assemble an adelic factorization from its archimedean product and the finite
product with integral tail. -/
theorem isAdelicFactorization_of_products
    (b : ∀ v : InfinitePlace F, PlaceGroupPoints F G (.inl v) → ℂ)
    (f : ∀ v : s, PlaceGroupPoints F G (.inr v.1) → ℂ)
    (a t : AdelicGroupPoints F G → ℂ)
    (ha : ∀ g, a g = ∏ v, b v (AdelicGroupPoints.atPlace F G (.inl v) g))
    (ht : ∀ g, t g = {x : AdelicGroupPoints F G | ∀ v ∉ s,
        AdelicGroupPoints.atPlace F G (.inr v) x ∈ U (.inr v)}.indicator
      (fun x => ∏ v : s, f v (AdelicGroupPoints.atPlace F G (.inr v.1) x)) g) :
    IsAdelicFactorization F (numberFieldLevelPlaces F s) (tensorLocalFactors F G s U b f) U
      (fun g => a g * t g) :=
  isAdelicFactorization_assembly F G s U b f a t ha ht

end Langlands.TraceFormula
