import Langlands.TraceFormula.Local.Equisingular

/-! # Convergence and relative rank zero for the local geometric weight -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- Absolute convergence, linearity and the two centralizer conventions.
In relative rank zero with mass one, comparison to the full-centralizer
integral uses the rational component count with compatible measures. -/
def SemisimpleJStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} {I : Type v} [Finite I]
    {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (D : ParabolicHeights θ τ I V) (dV : Measure V) [dV.IsAddHaarMeasure]
    {p : rationalPoints M} (S : SemisimpleModel θ (D.point p)) (hs : D.Equisingular S)
    {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg (neutralPoints S.i))
    (ω : rationalPoints G →* ℂˣ), Continuous (fun g => (ω g : ℂ)) →
    let B := rationalTwist θ
    let ambientPoint := D.point p
    let H := neutralPoints S.i
    let Z := B.centralizer ambientPoint
    let h : H ≤ Z := (schemeCentralizer G θ ambientPoint S.Z S.i S.represents).2.1
    let J := D.semisimpleJ dV S hs m ω
    (∀ f, Integrable (D.density dV S hs ω f) m.ν) ∧
    (∃ L : SchwartzBruhat (rationalPoints G) →ₗ[ℂ] ℂ, ∀ f, L f = J f) ∧
    (¬ H ≤ ω.ker → ∀ f, J f = 0) ∧
    (Subsingleton V → dV Set.univ = 1 →
      (∀ f, J f = sqrtDiscriminant θ ambientPoint * orbital B ambientPoint h m ω f) ∧
      (ω = 1 → ∀ (α : rationalPoints G →* rationalPoints G),
        (∀ g, α g = rationalPoints.mapEquiv θ g) →
        ∀ (hα : H ≤ twistedCentralizer α ambientPoint) f,
          J f = sqrtDiscriminant θ ambientPoint * twistedOrbitalIntegral α ambientPoint
            (m.ν.map (leftQuotientProjection hα)) f) ∧
      ((∀ z ∈ Z, ∀ a ∈ H, Commute z a) →
        ∀ n : OrbitMeasure dg Z, Nonempty (Components h m n) →
          ∀ f, (componentIndex H Z : ℂ)⁻¹ * J f =
            sqrtDiscriminant θ ambientPoint * orbital B ambientPoint le_rfl n ω f))

end Langlands.TraceFormula.Local
