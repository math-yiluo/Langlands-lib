import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectionShift

/-! # The central character in the twisted discrete spectrum -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

/-- Extend a character of the positive split centre by the identity value on the
norm-one factor, projecting to the centre by the inverse of its logarithm. -/
def splitCentreExtension (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (χ : canonicalSubgroup F G →* Circle) : AdelicGroupPoints F G →* Circle :=
  χ.comp ((positiveCentreLogEquiv F G hG).symm.toMonoidHom.comp
    (characterLogHom F G).toMonoidHom)

/-- The normalized central twist of Mœglin–Waldspurger X.5.1, extended to the
adelic group. Only the restriction of the conjugation action to the split centre
is required to have finite order. -/
def SplitCentreTwistStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (ω : AdelicGroupPoints F G →* Circle)
    (hτ : ∀ z ∈ canonicalSubgroup F G, τ z ∈ canonicalSubgroup F G),
    Continuous τ → Continuous ω →
    (∃ n : ℕ, 0 < n ∧ ∀ z ∈ canonicalSubgroup F G, τ^[n] z = z) →
    (∀ z ∈ canonicalSubgroup F G, τ z = z → ω z = 1) →
    ∃! ξ : AdelicGroupPoints F G →* Circle,
      Continuous ξ ∧
      (∀ g ∈ normOneSubgroup F G, ξ g = 1) ∧
      (∀ z ∈ canonicalSubgroup F G, τ z = z → ξ z = 1) ∧
      (∀ z ∈ canonicalSubgroup F G, ξ (τ z) = ξ z * ω z) ∧
      ξ = splitCentreExtension F G hG (ξ.comp (canonicalSubgroup F G).subtype) ∧
      (∃ p : RealCharacterDual F G →ₗ[ℝ] ℝ, ξ = heightTwist F G p) ∧
      (∀ χ : canonicalSubgroup F G →* Circle,
        (∀ z : canonicalSubgroup F G, τ z.val = z.val → χ z = 1) →
        (∀ z : canonicalSubgroup F G, χ ⟨τ z.val, hτ _ z.property⟩ = χ z * ω z.val) →
        χ = ξ.comp (canonicalSubgroup F G).subtype)

end Langlands.TraceFormula.TwistedDiscrete
