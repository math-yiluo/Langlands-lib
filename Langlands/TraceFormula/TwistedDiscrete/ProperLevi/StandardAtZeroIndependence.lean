import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder
import Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization

/-! # Change of parabolic for the standard global operators at zero -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Analysis
  Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.L2Factorization

/-- For standard operators at zero `I = M_{P|Q}(0)`, `I' = M_{P'|Q'}(0)`,
`A = M_{P'|P}(0)` and `B = M_{Q'|Q}(0)` between four parabolics of one Levi, the
cocycle relation `I' B = A I` holds, and for character-twisted right actions and
transfers `T, T'` with `T' A = B T` the compression of `ρ_{P'}(f) I' T'` to `A(S)`
is trace class with the same trace as the compression of `ρ_P(f) I T` to `S`. -/
def StandardAtZeroIndependenceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (P P' Q Q' : InducingParabolic D M),
    Q.Compatible P → Q'.Compatible P' → P.Compatible P' → Q.Compatible Q' →
    ∀ (I : Q.Space ≃ₗᵢ[ℂ] P.Space) (I' : Q'.Space ≃ₗᵢ[ℂ] P'.Space)
      (A : P.Space ≃ₗᵢ[ℂ] P'.Space) (B : Q.Space ≃ₗᵢ[ℂ] Q'.Space),
      Q.IsStandardAtZero P (I : Q.Space →L[ℂ] P.Space) →
      Q'.IsStandardAtZero P' (I' : Q'.Space →L[ℂ] P'.Space) →
      P.IsStandardAtZero P' (A : P.Space →L[ℂ] P'.Space) →
      Q.IsStandardAtZero Q' (B : Q.Space →L[ℂ] Q'.Space) →
      (∀ y, I' (B y) = A (I y)) ∧
      ∀ (ρP : Representation ℂ (AdelicGroupPoints F G) P.Space)
        (ρP' : Representation ℂ (AdelicGroupPoints F G) P'.Space)
        (hP : P.IsRightAction ρP) (hP' : P'.IsRightAction ρP')
        (ξ : AdelicGroupPoints F G →* Circle) (ν : Measure (AdelicGroupPoints F G))
        (hmeas : ∀ x, AEStronglyMeasurable (fun g => boundedAction (characterTwist ρP ξ)
          (norm_characterTwist hP.norm ξ) g x) ν)
        (hmeas' : ∀ x, AEStronglyMeasurable (fun g => boundedAction (characterTwist ρP' ξ)
          (norm_characterTwist hP'.norm ξ) g x) ν)
        (T : P.Space ≃ₗᵢ[ℂ] Q.Space) (T' : P'.Space ≃ₗᵢ[ℂ] Q'.Space),
        (∀ x, T' (A x) = B (T x)) →
        ∀ (S : Submodule ℂ P.Space) [CompleteSpace S]
          [CompleteSpace (S.map (A.toLinearEquiv : P.Space →ₗ[ℂ] P'.Space))]
          (f : AdelicGroupPoints F G → ℂ) (hf : Integrable f ν),
          IsTraceClass (E := S) (summandCompression S
            (testOperator ν (characterTwist ρP ξ) (norm_characterTwist hP.norm ξ) hmeas f hf ∘L
              (T.trans I).toContinuousLinearEquiv.toContinuousLinearMap)) →
          IsTraceClass (E := S.map (A.toLinearEquiv : P.Space →ₗ[ℂ] P'.Space))
            (summandCompression (S.map (A.toLinearEquiv : P.Space →ₗ[ℂ] P'.Space))
            (testOperator ν (characterTwist ρP' ξ) (norm_characterTwist hP'.norm ξ) hmeas' f hf ∘L
              (T'.trans I').toContinuousLinearEquiv.toContinuousLinearMap)) ∧
          operatorTrace (E := S.map (A.toLinearEquiv : P.Space →ₗ[ℂ] P'.Space))
            (summandCompression (S.map (A.toLinearEquiv : P.Space →ₗ[ℂ] P'.Space))
            (testOperator ν (characterTwist ρP' ξ) (norm_characterTwist hP'.norm ξ) hmeas' f hf ∘L
              (T'.trans I').toContinuousLinearEquiv.toContinuousLinearMap)) =
          operatorTrace (E := S) (summandCompression S
            (testOperator ν (characterTwist ρP ξ) (norm_characterTwist hP.norm ξ) hmeas f hf ∘L
              (T.trans I).toContinuousLinearEquiv.toContinuousLinearMap))

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
