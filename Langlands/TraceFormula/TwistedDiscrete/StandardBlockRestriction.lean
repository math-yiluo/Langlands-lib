import Langlands.TraceFormula.TwistedDiscrete.StandardBlockGerms
import Langlands.TraceFormula.TwistedDiscrete.AdjacentRestriction

/-! Restriction of common Levi charts and full imaginary operators to the adjacent interface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete
open GroupScheme Global Global.AdelicGroupPoints OrdinaryCoroots ProperLevi
  StandardWallParameters NormalizedDiscrete

/-- The common chart supplies all adjacent lifts. Restricting a standard
family gives one simultaneous regular expansion for each source vector. -/
def StandardBlockRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} {j : M ⟶ G} (Y : ParabolicModels D j)
    (C : Y.Charts), (∀ Q, Chart (Y.X Q) (C Q)) → ∀ (P : Par j),
      (∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M),
        IsSplitComponent a → ∀ (α : Labels j a P) (v : RealCharacterDual F M),
        IsCoroot j a α.val v → ∀ Q R, ProjectedWalls.Adjacent (positive j a P) α Q R →
          (Y.X R).WallChart (Y.X Q) (C R).toLinearMap v) ∧
      ∀ {I : Type*} [Fintype I] (d : Basis I ℝ (RealCharacterDual F M))
        (K : OpenSubgroup (FiniteAdelicGroupPoints F G)),
        IsCompact (K : Set (FiniteAdelicGroupPoints F G)) → finiteLevel K ≤ D.K →
        ∀ h : Y.Types K P, ∀ T, Y.Standard K d C h.val T → ∀ Q R,
          (Y.X R).StandardBlock (Y.X Q) (C R).toLinearMap d
            (U := ↥(Y.Block K h.val R)) (V := ↥(Y.Block K h.val Q))
            (Y.Block K h.val R).subtypeₗᵢ (Y.Block K h.val Q).subtypeₗᵢ (T Q R)

end Langlands.TraceFormula.TwistedDiscrete
