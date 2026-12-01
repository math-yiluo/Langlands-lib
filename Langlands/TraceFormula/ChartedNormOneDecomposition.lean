import Langlands.TraceFormula.NormOneTwoPlacePositiveTensor
import Langlands.TraceFormula.MatchingOrbitalProduct

/-!
# The two-place decomposition of the norm-one group in local charts

The norm-one adelic group of a group scheme over a number field is the product of its local
points at two finite places and of its norm-one away group. This module composes that
decomposition with charts of the two local groups, computes its inverse, expresses the
canonical average of a function with two local factors in the charted coordinates, and
computes the away coordinate of a rational point.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {p₁ p₂ : Langlands.Global.FinitePlace F}
  {X₁ X₂ : Type} [Group X₁] [Group X₂] [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- The two-place decomposition of the norm-one group, with the two local groups replaced by
their images under charts. -/
def chartedNormOneDecomposition (q : CanonicalNormOneProjection F G) (hne : p₁ ≠ p₂)
    (c₁ : PlaceGroupPoints F G (.inr p₁) ≃ₜ* X₁) (c₂ : PlaceGroupPoints F G (.inr p₂) ≃ₜ* X₂) :
    ((X₁ × X₂) × normOneAwayTwoFinitePlaces F G p₁ p₂) ≃ₜ* normOneSubgroup F G :=
  (Langlands.JacquetLanglands.continuousMulEquivProdCongr
      (Langlands.JacquetLanglands.continuousMulEquivProdCongr c₁ c₂)
      (ContinuousMulEquiv.refl (normOneAwayTwoFinitePlaces F G p₁ p₂))).symm.trans
    (normOneTwoFinitePlaceDecomposition F G p₁ p₂ q hne)

variable (q : CanonicalNormOneProjection F G) (hne : p₁ ≠ p₂)
  (c₁ : PlaceGroupPoints F G (.inr p₁) ≃ₜ* X₁) (c₂ : PlaceGroupPoints F G (.inr p₂) ≃ₜ* X₂)

theorem chartedNormOneDecomposition_apply
    (x : (X₁ × X₂) × normOneAwayTwoFinitePlaces F G p₁ p₂) :
    chartedNormOneDecomposition q hne c₁ c₂ x =
      normOneTwoFinitePlaceDecomposition F G p₁ p₂ q hne ((c₁.symm x.1.1, c₂.symm x.1.2), x.2) :=
  rfl

/-- The charted coordinates of a norm-one point: the charts of its two local components and
its away factor. -/
theorem chartedNormOneDecomposition_symm_apply (y : normOneSubgroup F G) :
    (chartedNormOneDecomposition q hne c₁ c₂).symm y =
      ((c₁ (atPlace F G (.inr p₁) y.val), c₂ (atPlace F G (.inr p₂) y.val)),
        normOneAwayFactor F G p₁ p₂ q hne y) :=
  rfl

/-- The canonical average of `z ↦ f₁(c₁ z_{p₁}) f₂(c₂ z_{p₂}) fw(z)`, with `fw` invariant
under the points at `p₁` and `p₂`, is `f₁ ⊗ f₂ ⊗ W` in the charted coordinates, where `W` is
the canonical average of `fw` on the norm-one away group. -/
theorem canonicalNormOneAverage_charted (hG : IsConnectedReductive G)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) (fw : AdelicGroupPoints F G → ℂ)
    (h₁ : ∀ z y, fw (z * finitePlacePointInclusion F G p₁ y) = fw z)
    (h₂ : ∀ z y, fw (z * finitePlacePointInclusion F G p₂ y) = fw z) :
    canonicalNormOneAverage F G hG
        (fun z => f₁ (c₁ (atPlace F G (.inr p₁) z)) * f₂ (c₂ (atPlace F G (.inr p₂) z)) * fw z) =
      fun y => f₁ ((chartedNormOneDecomposition q hne c₁ c₂).symm y).1.1 *
        f₂ ((chartedNormOneDecomposition q hne c₁ c₂).symm y).1.2 *
        canonicalNormOneAverage F G hG fw
          ((chartedNormOneDecomposition q hne c₁ c₂).symm y).2.val := by
  funext y
  let D₀ := normOneTwoFinitePlaceDecomposition F G p₁ p₂ q hne
  have key := canonicalNormOneAverage_twoFinitePlace F G p₁ p₂ hG q hne
    (fun l => f₁ (c₁ l)) (fun l => f₂ (c₂ l)) fw h₁ h₂ (D₀.symm y)
  rw [D₀.apply_symm_apply] at key
  exact key

/-- A canonical norm-one projection fixes the rational points. -/
theorem CanonicalNormOneProjection.proj_rational (r : RationalGroupPoints F G) :
    q.proj (rational F G r) = rationalNormOne F G r :=
  q.fixes (rationalNormOne F G r)

/-- The away coordinate of a rational norm-one point is the norm-one projection of the away
component of the rational point. -/
theorem normOneAwayFactor_rationalNormOne (r : RationalGroupPoints F G) :
    normOneAwayFactor F G p₁ p₂ q hne (rationalNormOne F G r) =
      normOneAwayProjection F G p₁ p₂ q (awayTwoFinitePlaceProjection F G p₁ p₂ hne
        (rational F G r)) := by
  rw [normOneAwayProjection_awayTwoFinitePlaceProjection F G p₁ p₂ q hne,
    CanonicalNormOneProjection.proj_rational]

end Langlands.TraceFormula
