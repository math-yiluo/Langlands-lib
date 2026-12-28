import Langlands.Endoscopy.SimultaneousTransfer.LeviAmbientSemisimple
import Langlands.TraceFormula.Local.EquisingularJ

/-! # Rational Jordan data in a twisted Levi chart -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.Local
open GroupScheme
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe v w

/-- Each twisted Levi point has rational Jordan data compatible with the
ambient chart. The Levi semisimple point is independent of those data. -/
def LocalJordanStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} {I : Type v} [Finite I]
    {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (D : ParabolicHeights θ τ I V) (p : rationalPoints M),
    Nonempty (D.Jordan p) ∧ ∀ J J' : D.Jordan p, J.s = J'.s

end Langlands.TraceFormula.Local
