import Langlands.TraceFormula.Local.ArthurWeighted
import Langlands.Endoscopy.Weighted.LogCharts

/-! # Arthur's limit after reduction to polynomial logarithms -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme HarmonicAnalysis Endoscopy.SimultaneousTransfer GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus IsRadius)
open Endoscopy.Weighted.Unramified (chartFunctions)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- The analytic step of the Arthur limit for arbitrary Jordan data. If the
perturbation sum agrees near the identity off the root walls with a finite
combination of logarithmic integrals over compact sets, it converges to the
specialization of that combination at the identity. The power in the error
bound is uniform over the combinations of a given degree bound. -/
def ArthurChartLimitStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
    [IsUltrametricDist F] [ProperSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {T : Type} [Fintype T] (d : Torus F T → ℝ), IsRadius d →
    ∀ D : ℕ, ∃ e : ℝ, 0 < e ∧
    ∀ {G M : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
      {θ : G ≅ G} {τ : M ≅ M}
      {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
      (X : ArthurData θ τ R a T) {p : rationalPoints M} (J : X.A.Jordan p)
      (Q : ArthurCorrection J R a) (C : PointCentralizer τ p)
      {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
      (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ)
      (f : SchwartzBruhat (rationalPoints G)),
      let l := 𝓝[offRootWalls R a F X.χ] (1 : Torus F T)
      l.NeBot → ∀ g ∈ Submodule.span ℂ (chartFunctions d D),
      X.arthurSum J Q C m ω f =ᶠ[l] g →
        Tendsto (X.arthurSum J Q C m ω f) l (𝓝 (g 1)) ∧
        X.arthurWeightedJ J Q C m ω f = g 1 ∧
        ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in l,
          ‖X.arthurSum J Q C m ω f t - g 1‖ ≤ B * d t ^ e

end Langlands.TraceFormula.Local
