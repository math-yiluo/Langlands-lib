import Langlands.TraceFormula.Local.ArthurPositionStatement

/-! # The equisingular integrals in the perturbation sum -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer GMFamily Stabilization.Local.Weighted
open QuotientIntegration HarmonicAnalysis
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe w

/-- Identification of a perturbation term with the integral in a specified Levi chart.
The centralizer equality transports the orbital measure with no change of scale. -/
def ArthurData.IsPerturbedTerm
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} {σ : N ≅ N}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
    {p : rationalPoints M} (J : X.A.Jordan p) (C : PointCentralizer τ p)
    (t : Torus F T) (L : leviSpaces R a) {b : Submodule ℝ E}
    (D : ArthurHeights θ σ R b) (y : rationalPoints N) : Prop :=
  ∃ (K : D.Jordan y) (B : PointCentralizer θ (D.point y)) (hs : D.EquisingularAt B)
      (h : neutralPoints B.i = X.stabilizer C),
    D.point y = X.A.point (X.cen t * p) ∧
    D.point K.s = X.A.point (X.cen t * J.s) ∧
    ∀ {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
      (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ),
      Continuous (fun g => (ω g : ℂ)) → ∀ f : SchwartzBruhat (rationalPoints G),
        Integrable (X.density ω C f t L) m.ν ∧
        X.perturbedJ J C m ω f t L = D.equisingularJ volume K B hs (h ▸ m) ω f

/-- In compatible split coordinates the approach to one is nontrivial. For every
twisted Levi point, eventually each perturbation term is an absolutely convergent
equisingular integral in the designated Levi chart. -/
def ArthurTermsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T), X.HasAdjointWeights →
    (𝓝[offRootWalls R a F X.χ] (1 : Torus F T)).NeBot ∧
    ∀ p : rationalPoints M, Nonempty (X.A.Jordan p) ∧ Nonempty (PointCentralizer τ p) ∧
    ∀ (J : X.A.Jordan p) (C : PointCentralizer τ p),
    ∀ᶠ t in 𝓝[offRootWalls R a F X.χ] (1 : Torus F T), ∀ L : leviSpaces R a,
      if L.val = a then X.IsPerturbedTerm J C t L X.A (X.cen t * p)
      else X.IsPerturbedTerm J C t L (X.larger L).heights
        (rationalPoints.map (X.larger L).incl (X.cen t * p))

end Langlands.TraceFormula.Local
