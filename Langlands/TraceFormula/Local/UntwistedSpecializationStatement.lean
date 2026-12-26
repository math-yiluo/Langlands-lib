import Langlands.TraceFormula.Local.UntwistedSpecialization

/-! # The untwisted specialization of the p-adic weighted orbital integrals

For `θ = 1` and `ω = 1`, the twisted weighted orbital integrals of Mœglin–Waldspurger
II.1.2 over a nonarchimedean local field are Arthur's ordinary weighted orbital integrals:
the twisted space is the group acting on itself by conjugation, the discriminant factor is
`|D^G(γ)|^{1/2}`, and the integrands are `f(x⁻¹ γ x)` times the weights. -/

noncomputable section

set_option autoImplicit false

open Classical
open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis GMFamily LocalField
open Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- The untwisted specialization (`θ = 1`, `ω = 1`) over a nonarchimedean local field:

1. the twisted space of `θ = 1` is `G(F)` acting on itself by conjugation;
2. the discriminant factor of `θ = 1` is the ordinary `|D^G(y)|^{1/2}`;
3. at an equisingular point `p = u s`, `equisingularJ` with `ω = 1` is
   `|D^G(s)|^{1/2} ∫ f(x⁻¹ p x) v(x) dν(x)` over the quotient by the neutral full
   centralizer, `v` the hull volume of the heights;
4. at an arbitrary point, `arthurWeightedJ` with `ω = 1` is the limit, as `t → 1` off the
   root walls, of `∑_L r^Art_L(t) |D^G(t s)|^{1/2} ∫ f(x⁻¹ (t p) x) v_L(x) dν(x)`. -/
def UntwistedSpecializationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (τ : M ≅ M),
    rationalTwist (Iso.refl G) = TwistedSpace.ordinary (rationalPoints G) ∧
    sqrtDiscriminant (Iso.refl G) = ordinarySqrtDiscriminant (G := G) ∧
    (∀ {I : Type v} [Finite I] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
        [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
        (D : ParabolicHeights (Iso.refl G) τ I V) (dV : Measure V) [dV.IsAddHaarMeasure]
        {p : rationalPoints M} (J : D.Jordan p) (C : PointCentralizer (Iso.refl G) (D.point p))
        (hs : D.EquisingularAt C) {dg : Measure (rationalPoints G)}
        (m : OrbitMeasure dg (neutralPoints C.i)) (f : SchwartzBruhat (rationalPoints G)),
      D.equisingularJ dV J C hs m 1 f =
        ordinarySqrtDiscriminant (D.point J.s) *
          ∫ q, conjugationOrbit (D.point p)
              ((schemeCentralizer G (Iso.refl G) (D.point p) C.Z C.i C.represents).2.1.trans
                (rationalTwist_refl_centralizer_le _)) f q *
            (D.centralizerWeight dV C hs q : ℂ) ∂m.ν) ∧
    ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
      {T : Type} [Fintype T] (X : ArthurData (Iso.refl G) τ R a T)
      {p : rationalPoints M} (J : X.A.Jordan p) (Q : ArthurCorrection J R a)
      (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)}
      (m : OrbitMeasure dg (X.stabilizer C)) (f : SchwartzBruhat (rationalPoints G)),
      X.arthurWeightedJ J Q C m 1 f = limUnder (𝓝[offRootWalls R a F X.χ] 1) (fun t =>
        ∑ L : leviSpaces R a, leviCorrection R a L.val (X.arthurFamily Q t) *
          (ordinarySqrtDiscriminant (X.A.point (X.cen t * J.s)) *
            ∫ q, conjugationOrbit (X.A.point (X.cen t * p))
                ((X.perturbation_le C t).trans (rationalTwist_refl_centralizer_le _)) f q *
              (X.quotientWeight C L q : ℂ) ∂m.ν))

end Langlands.TraceFormula.Local
