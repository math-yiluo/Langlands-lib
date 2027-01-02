import Langlands.TraceFormula.TwistedDiscrete.OrdinaryCoroots
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero
import Langlands.Global.AdelicEisensteinConstantTermStatement

/-! Spectral parameters in a common Levi chart and restriction along a wall. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete
open GroupScheme Global Global.AdelicGroupPoints OrdinaryCoroots ProperLevi
  Automorphic.GroupSchemeFunctions

namespace StandardWallParameters

variable {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X Y : InducingParabolic D M)

/-- Common complex parameters, written as functionals on the Levi heights. -/
abbrev Parameter (F : Type) [Field F] (M : GroupScheme (Spec (CommRingCat.of F))) :=
  RealCharacterDual F M →ₗ[ℝ] ℂ

/-- The full imaginary subspace, including the central directions. -/
def Imaginary (z : Parameter F M) : Prop := ∀ x, (z x).re = 0

/-- Identify a common parameter by restriction to the Levi. -/
structure Chart (C : Parameter F M ≃ₗ[ℂ] ComplexCharacterParameter F X.P) : Prop where
  pairing : ∀ z, complexParameterPairing F M (parameterRestrict X.l (C z)) = z
  imaginary : ∀ z, Imaginary z ↔ C z ∈ Set.range (imaginaryParameter F X.P)

/-- The kernel directions are exactly the restrictions of parameters of the
outer parabolic. On the imaginary axis the lift can be taken imaginary. -/
def Wall (C : Parameter F M ≃ₗ[ℂ] ComplexCharacterParameter F X.P)
    (v : RealCharacterDual F M) : Prop :=
  ∃ (W : RationalRankOneWallData (X.l ≫ X.p) (SubgroupFunctor.range X.p)
      (SubgroupFunctor.range Y.p)) (f : X.P ⟶ W.P) (g : Y.P ⟶ W.P)
      (_ : IsAffine W.P.X.left) (_ : IsClosedImmersion W.p.hom.hom.left),
    f ≫ W.p = X.p ∧ g ≫ W.p = Y.p ∧ IsIwasawaCompact W.p D.K ∧
    (∀ z : Parameter F M, z v = 0 ↔ ∃ u, parameterRestrict f u = C z) ∧
    ∀ z, Imaginary z → z v = 0 → ∃ u, parameterRestrict f (imaginaryParameter F W.P u) = C z

end StandardWallParameters

open StandardWallParameters

/-- Parabolic charts agree under transport, and an adjacent coroot cuts out
exactly the shifts coming from the corresponding larger parabolic. -/
def StandardWallParametersStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M),
    (∃ C, Chart X C) ∧
    ∀ (Y : InducingParabolic D M), X.Compatible Y → ∀ C C', Chart X C → Chart Y C' →
      IsRationalLeviSubgroup Y.l ∧ IsWeylConjugation X.p X.l Y.p Y.l 1 (𝟙 M) ∧
      IsUnipotent Y.U ∧
      (∀ z, parameterRestrict Y.π (parameterRestrict X.l (C z)) = C' z) ∧
      ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M)
        (P Q R : Par (X.l ≫ X.p)) (α : Labels (X.l ≫ X.p) a P) (v : RealCharacterDual F M),
        IsConnectedReductive G → IsSplitComponent a → SubgroupFunctor.range Y.p = Q.val →
        SubgroupFunctor.range X.p = R.val → IsCoroot (X.l ≫ X.p) a α.val v →
        ProjectedWalls.Adjacent (positive (X.l ≫ X.p) a P) α Q R →
        Wall X Y C v ∧ ∃ ω : Parameter F M, ω v = 1 ∧ ∀ x, (ω x).im = 0

end Langlands.TraceFormula.TwistedDiscrete
