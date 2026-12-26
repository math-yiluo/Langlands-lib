import Langlands.TraceFormula.Local.EquisingularJ

/-! # Laws of the equisingular weighted orbital integral

Absolute convergence, linearity, boundedness on tests supported in a fixed compact
set, dependence on the Haar measures and vanishing for characters nontrivial on the
full twisted centralizer in `M`, for `ParabolicHeights.equisingularJ`
(Mœglin–Waldspurger II.1.2, first case). -/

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

/-- For a continuous character `ω`: the density of `equisingularJ` is integrable for
every Schwartz–Bruhat test, `equisingularJ` is a linear form, it is bounded by a
multiple of the supremum norm on the tests supported in a fixed compact set, it
scales by `c / d` when the ambient Haar measure is multiplied by `c` and the Haar
measure of the neutral centralizer by `d`, and it vanishes identically when `ω` is
nontrivial on the full twisted centralizer `Z_M(γ; F)` of the point in `M(F)`. -/
def EquisingularJLawsStatement : Prop :=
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
    (∀ f : SchwartzBruhat (rationalPoints G),
      Integrable (D.centralizerDensity dV C hs ω f) m.ν) ∧
    (∃ L : SchwartzBruhat (rationalPoints G) →ₗ[ℂ] ℂ,
      ∀ f, L f = D.equisingularJ dV J C hs m ω f) ∧
    (∀ S : Set (rationalPoints G), IsCompact S → ∃ c : ℝ,
      ∀ (f : SchwartzBruhat (rationalPoints G)) (b : ℝ), (∀ x, x ∉ S → f x = 0) →
        (∀ x, ‖f x‖ ≤ b) → ‖D.equisingularJ dV J C hs m ω f‖ ≤ c * b) ∧
    (∀ {dg' : Measure (rationalPoints G)} [dg'.IsHaarMeasure]
      (m' : OrbitMeasure dg' (neutralPoints C.i)) (c d : ℝ≥0), 0 < d →
      dg' = c • dg → m'.dh = d • m.dh → ∀ f : SchwartzBruhat (rationalPoints G),
        D.equisingularJ dV J C hs m' ω f =
          (((c : ℝ) / (d : ℝ) : ℝ) : ℂ) * D.equisingularJ dV J C hs m ω f) ∧
    ((∃ z : rationalPoints M, (rationalTwist τ).conj z p = p ∧
        ω ((D.parabolic D.base).chart.i z) ≠ 1) →
      ∀ f : SchwartzBruhat (rationalPoints G), D.equisingularJ dV J C hs m ω f = 0)

end Langlands.TraceFormula.Local
