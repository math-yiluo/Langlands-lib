import Langlands.TraceFormula.Local.ArthurPositionStatement

/-! # The corrected integral on the fixed centralizer quotient -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus eval)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe w

/-- The single integral form of the perturbation sum. The root list, logarithmic
coefficients and neighbourhood work simultaneously for all Haar data, continuous
characters and tests. -/
def ArthurIntegralStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T), X.HasAdjointWeights →
    ∀ {p : rationalPoints M} (J : X.A.Jordan p) (Q : ArthurCorrection J R a)
      (C : PointCentralizer τ p),
    (∀ β ∈ Q.roots, ∃ c : ℝ, restrictedRoot a (Q.coroot β) = c • restrictedRoot a β) →
    let l := 𝓝[offRootWalls R a F X.χ] (1 : Torus F T)
    l.NeBot ∧
    ∃ (n : ℕ) (α : Fin n → ↥((restrictedRoots a R).erase 0)) (q : a → ℝ),
      n + Module.finrank F (LinearMap.ker (LinearMap.id - adjointDifferential τ J.s)) =
        Module.finrank F (LinearMap.ker (LinearMap.id - adjointDifferential θ (X.A.point J.s))) ∧
      (∀ ξ, projectedRho a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β) ξ =
        q ξ • ξ) ∧
      ∀ᶠ t in l, ∀ {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
        (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ),
        Continuous (fun g => (ω g : ℂ)) → ∀ f : SchwartzBruhat (rationalPoints G),
          let d := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (∏ k, (1 - (eval (X.χ (α k)) t : F))))
          let b := perturbationBase a F X.χ t
          let c := fun L : leviSpaces R a =>
            let U := R.filter fun β => restrictedRoot L.val β = 0
            let r := Module.finrank ℝ a - Module.finrank ℝ L.val
            ∑ B ∈ ((restrictedRoots a U).erase 0).powersetCard r,
              (gramVolume (fun ξ : B => (ξ : a)) : ℂ) *
                ∏ ξ ∈ B, ((q ξ * Real.log (b ξ) / 2 : ℝ) : ℂ)
          let h := fun z : LeftQuotient (X.stabilizer C) =>
            weightedOrbit (rationalTwist θ) (X.A.point (X.cen t * p))
              (X.perturbation_le C t) ω f z *
            ∑ L : leviSpaces R a, c L * (X.quotientWeight C L z : ℂ)
          Integrable h m.ν ∧ X.arthurSum J Q C m ω f t =
            (d : ℂ) * sqrtDiscriminant θ (X.A.point J.s) * ∫ z, h z ∂m.ν

end Langlands.TraceFormula.Local
