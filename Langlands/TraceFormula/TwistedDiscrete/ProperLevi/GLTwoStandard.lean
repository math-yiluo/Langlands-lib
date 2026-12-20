import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorels
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroAction
import Langlands.GroupScheme.GaloisPointRational
import Langlands.Global.AdelicWeilPointTransport

/-! # The completed standard operator for the two exchanges in degree two -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

local notation "Ad" => AdelicGroupPoints ℚ GLTwo.G
local notation "wA" => rational ℚ GLTwo.G (GaloisPointComparison.rationalCoeffEquiv ℚ GLTwo.G GLTwo.w)

namespace GLTwoBorels

/-- Realization of one of the exchanges with a specified return operator and
source model. The two auxiliary characters are trivial. -/
def HasStandardTwist (b : GLTwoBorels) (I : b.Y.Space ≃ₗᵢ[ℂ] b.X.Space)
    (ρ : Representation ℂ Ad b.X.Space)
    (R : Realization (characterTwist ρ 1) (parabolicQuotientSubgroup ℚ b.X.p b.X.iU b.X.l))
    (θ : Ad ≃* Ad) : Prop :=
  let Γ := parabolicQuotientSubgroup ℚ b.X.p b.X.iU b.X.l
  ∃ (σ : Representation ℂ Ad b.Y.Space)
    (S : Realization (characterTwist σ 1) (Γ.map (adjoint θ wA).toMonoidHom))
    (T : Ad → b.X.Space ≃ₗᵢ[ℂ] b.Y.Space),
    b.Y.IsRightAction σ ∧ IsIntertwiner σ ρ I ∧
    IsIntertwiner (characterTwist σ 1) (characterTwist ρ 1) I ∧
    ∀ a, RealizesTransfer θ 1 Γ (fun _ _ => rfl) wA a R S (T a) ∧
      TwistCovariant (characterTwist ρ 1) (adjoint θ a) 1 ((T a).trans I)

end GLTwoBorels

/-- For the ordinary and pinned exchanges, one and the same standard operator
back to the upper Borel completes the two families of twists. -/
def GLTwoStandardStatement : Prop :=
  Nonempty GLTwoBorels ∧ ∀ b : GLTwoBorels,
    (∀ v, b.Y.IsForm v → ∃ (m : ℕ) (ψ : Fin m → Ad → ℂ)
        (c : Fin m → ComplexCharacterParameter ℚ b.Y.P → ℂ)
        (Ω : Set (ComplexCharacterParameter ℚ b.Y.P)),
      b.Y.Expansion b.X v ψ c Ω) ∧
    ∃ I : b.Y.Space ≃ₗᵢ[ℂ] b.X.Space,
      b.Y.IsStandardAtZero b.X (I : b.Y.Space →L[ℂ] b.X.Space) ∧
      (∀ S, b.Y.IsStandardAtZero b.X S → S = (I : b.Y.Space →L[ℂ] b.X.Space)) ∧
      b.X.IsStandardAtZero b.Y (I.symm : b.X.Space →L[ℂ] b.Y.Space) ∧
      ContinuousLinearMap.adjoint (I : b.Y.Space →L[ℂ] b.X.Space) =
        (I.symm : b.X.Space →L[ℂ] b.Y.Space) ∧
      ∃ (ρ : Representation ℂ Ad b.X.Space)
        (R : Realization (characterTwist ρ 1) (parabolicQuotientSubgroup ℚ b.X.p b.X.iU b.X.l)),
        b.X.IsRightAction ρ ∧ b.HasStandardTwist I ρ R (MulEquiv.refl _) ∧
          b.HasStandardTwist I ρ R (adelicPointsIso ℚ GLTwo.θ).toMulEquiv

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
