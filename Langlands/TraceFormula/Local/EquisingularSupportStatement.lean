import Langlands.TraceFormula.Local.EquisingularJ

/-! # Uniform compact containment modulo the Levi at an equisingular point -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w

/-- Near an equisingular Levi point, the conjugators meeting a compact target
lie in the product of the Levi and a fixed compact set. A sufficiently small
central multiplier therefore leaves the orbital test function unchanged
simultaneously at all conjugators. -/
def EquisingularSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {I : Type v} [Finite I] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : ParabolicHeights θ τ I V)
    {p : rationalPoints M} (B : PointCentralizer θ (D.point p)), D.EquisingularAt B →
    (∀ S : Set (rationalPoints G), IsCompact S →
      ∃ K : Set (rationalPoints G), IsCompact K ∧
        ∀ᶠ y in 𝓝 p, ∀ x, (rationalTwist θ).conj x (D.point y) ∈ S →
          ∃ (m : rationalPoints M) (g : rationalPoints G), g ∈ K ∧
            x = (D.parabolic D.base).chart.i m * g) ∧
    (∀ f : SchwartzBruhat (rationalPoints G),
      ∀ᶠ z in 𝓝 (1 : rationalPoints M), z ∈ Subgroup.center (rationalPoints M) →
        ∀ x, f ((rationalTwist θ).conj x (D.point (z * p))) =
          f ((rationalTwist θ).conj x (D.point p)))

end Langlands.TraceFormula.Local
