import Langlands.TraceFormula.Local.EquisingularJ

/-! # Analytic reduction for equisingular weighted orbital integrals -/

noncomputable section

set_option autoImplicit false

open Classical
open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped NNReal

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis LocalField
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- The parabolic weight is bounded above in norm over compact orbit supports. Haar
scaling and vanishing hold without an integrability hypothesis. The analytic estimates
follow for semisimple points, from integrability without the parabolic weight, or from
local finiteness of orbital measure and boundedness of the character on orbit supports. -/
def EquisingularJBoundsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} {I : Type v} [Finite I]
    {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (D : ParabolicHeights θ τ I V) (dV : Measure V) [dV.IsAddHaarMeasure]
    {p : rationalPoints M} (J : D.Jordan p) (C : PointCentralizer θ (D.point p))
    (hs : D.EquisingularAt C) {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg (neutralPoints C.i)) (ω : rationalPoints G →* ℂˣ),
    Continuous (fun g => (ω g : ℂ)) →
    let h := (schemeCentralizer G θ (D.point p) C.Z C.i C.represents).2.1
    let π := cosetOrbit (rationalTwist θ) (D.point p) h
    (∀ S : Set (rationalPoints G), IsCompact S → ∃ c : ℝ, ∀ q, π q ∈ S →
      ‖D.centralizerWeight dV C hs q‖ ≤ c) ∧
    (∀ {dg' : Measure (rationalPoints G)} [dg'.IsHaarMeasure]
      (m' : OrbitMeasure dg' (neutralPoints C.i)) (c d : ℝ≥0), 0 < d →
      dg' = c • dg → m'.dh = d • m.dh → ∀ f : SchwartzBruhat (rationalPoints G),
        D.equisingularJ dV J C hs m' ω f =
          (((c : ℝ) / (d : ℝ) : ℝ) : ℂ) * D.equisingularJ dV J C hs m ω f) ∧
    ((∃ z : rationalPoints M, (rationalTwist τ).conj z p = p ∧
        ω ((D.parabolic D.base).chart.i z) ≠ 1) →
      ∀ f : SchwartzBruhat (rationalPoints G), D.equisingularJ dV J C hs m ω f = 0) ∧
    ((TwistedSemisimple θ (D.point p) ∨
      (∀ f : SchwartzBruhat (rationalPoints G),
        Integrable (weightedOrbit (rationalTwist θ) (D.point p) h ω f) m.ν) ∨
      (∀ S : Set (rationalPoints G), IsCompact S → m.ν (π ⁻¹' S) ≠ ⊤ ∧
        ∃ b : ℝ, ∀ x, (rationalTwist θ).conj x (D.point p) ∈ S → ‖(ω x : ℂ)‖ ≤ b)) →
    (∀ f : SchwartzBruhat (rationalPoints G),
      Integrable (D.centralizerDensity dV C hs ω f) m.ν) ∧
    (∃ L : SchwartzBruhat (rationalPoints G) →ₗ[ℂ] ℂ,
      ∀ f, L f = D.equisingularJ dV J C hs m ω f) ∧
    (∀ S : Set (rationalPoints G), IsCompact S → ∃ c : ℝ,
      ∀ (f : SchwartzBruhat (rationalPoints G)) (b : ℝ), (∀ x, x ∉ S → f x = 0) →
        (∀ x, ‖f x‖ ≤ b) → ‖D.equisingularJ dV J C hs m ω f‖ ≤ c * b))

end Langlands.TraceFormula.Local
