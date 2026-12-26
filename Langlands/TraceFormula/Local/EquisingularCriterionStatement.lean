import Langlands.TraceFormula.Local.EquisingularJ
import Langlands.GroupScheme.Reductive.Basic

/-! # The equisingularity criterion

Mœglin–Waldspurger II.1.2(1): for a point `γ = uη` of a twisted Levi space with
semisimple part `η`, the connected twisted centralizer `G_γ` lies in `M` exactly
when `G_η` does. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w

/-- MW II.1.2(1): for a Jordan decomposition `γ = uη` in the twisted Levi space of
connected reductive groups, the connected full twisted centralizer `G_γ` factors
through `M` exactly when the connected twisted centralizer `G_η` of the semisimple
part does. -/
def EquisingularCriterionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom],
    IsConnectedReductive G → IsConnectedReductive M →
    ∀ {θ : G ≅ G} {τ : M ≅ M} {I : Type v} [Finite I]
      {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (D : ParabolicHeights θ τ I V) {p : rationalPoints M} (J : D.Jordan p)
      (C : PointCentralizer θ (D.point p)),
      D.EquisingularAt C ↔ D.Equisingular J.ambient

end Langlands.TraceFormula.Local
