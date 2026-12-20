import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.Global.AdelicImaginaryIntertwiningFiniteFamilies
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The standard global operator at zero between parabolics of one Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Global Langlands.Global.AdelicGroupPoints

namespace InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X Y : InducingParabolic D M)

/-- Equality of the embedded Levi and compatibility of the parameter measures. -/
structure Compatible : Prop where
  levi : X.l ≫ X.p = Y.l ≫ Y.p
  charts : MeasurePreserving (fun x => Y.e.symm (realWeylParameter X.l (𝟙 M) Y.π (X.e x)))
    volume volume

/-- Expansion for the change from `X` to `Y`, with identity on the common Levi. -/
abbrev Expansion (v : AdelicGroupPoints F G → ℂ) {m : ℕ}
    (ψ : Fin m → AdelicGroupPoints F G → ℂ)
    (c : Fin m → ComplexCharacterParameter F X.P → ℂ) (Ω : Set (ComplexCharacterParameter F X.P)) :
    Prop :=
  IsRegularIntertwiningExpansion X.hK Y.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT
    Y.iU Y.l Y.π 1 (𝟙 M) v ψ c Ω

/-- A bounded map agrees at zero with every regular finite expansion on inducing forms. -/
def IsStandardAtZero (T : X.Space →L[ℂ] Y.Space) : Prop :=
  ∀ {v h}, X.IsForm v → X.Represents h v →
    ∀ {m : ℕ} {ψ : Fin m → AdelicGroupPoints F G → ℂ}
      {c : Fin m → ComplexCharacterParameter F X.P → ℂ} {Ω : Set (ComplexCharacterParameter F X.P)},
      X.Expansion Y v ψ c Ω → Y.Represents (T h) (fun g => ∑ j, c j 0 * ψ j g)

end InducingParabolic

/-- Regularity, unique unitary extension, reversal by the adjoint and the change of
parabolic law on the full completed spaces. -/
def StandardAtZeroStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X Y : InducingParabolic D M), X.Compatible Y →
    (∀ v, X.IsForm v → ∃ (m : ℕ) (ψ : Fin m → AdelicGroupPoints F G → ℂ)
        (c : Fin m → ComplexCharacterParameter F X.P → ℂ) (Ω : Set (ComplexCharacterParameter F X.P)),
      X.Expansion Y v ψ c Ω) ∧
    ∃ T : X.Space ≃ₗᵢ[ℂ] Y.Space,
      X.IsStandardAtZero Y (T : X.Space →L[ℂ] Y.Space) ∧
      (∀ S, X.IsStandardAtZero Y S → S = (T : X.Space →L[ℂ] Y.Space)) ∧
      Y.IsStandardAtZero X (T.symm : Y.Space →L[ℂ] X.Space) ∧
      ContinuousLinearMap.adjoint (T : X.Space →L[ℂ] Y.Space) =
        (T.symm : Y.Space →L[ℂ] X.Space) ∧
      ∀ (Z : InducingParabolic D M), Y.Compatible Z → ∀ S, Y.IsStandardAtZero Z S →
        X.IsStandardAtZero Z (S.comp (T : X.Space →L[ℂ] Y.Space))

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
