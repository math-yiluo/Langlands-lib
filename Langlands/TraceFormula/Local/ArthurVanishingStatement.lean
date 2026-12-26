import Langlands.TraceFormula.Local.ArthurWeighted

/-! # Vanishing of Arthur's limit for characters nontrivial on the centralizer

Mœglin–Waldspurger II.1.2, p. 186: the weighted orbital integral
`J^G_M(γ, ω, f)` vanishes when `ω` is nontrivial on the full twisted centralizer
`Z_M(γ; F)`. -/

noncomputable section

set_option autoImplicit false

open Classical
open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis GMFamily LocalField
open Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

/-- If some rational point `z` of `M` fixes `γ = p` under twisted conjugation and
`ω(z) ≠ 1`, then for all rank-one data, Haar measures and tests, Arthur's perturbation
sum vanishes at every perturbation, and, when every nonzero restricted root is a
nonzero character `χ_α`, so does Arthur's limit `arthurWeightedJ`. -/
def ArthurVanishingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
    {p : rationalPoints M} (J : X.A.Jordan p) (C : PointCentralizer τ p)
    (ω : rationalPoints G →* ℂˣ),
    (∃ z : rationalPoints M, (rationalTwist τ).conj z p = p ∧
      ω ((X.A.parabolic X.A.base).chart.i z) ≠ 1) →
    ∀ (Q : ArthurCorrection J R a) {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
      (m : OrbitMeasure dg (X.stabilizer C)) (f : SchwartzBruhat (rationalPoints G)),
      (∀ t, X.arthurSum J Q C m ω f t = 0) ∧
      ((∀ α ∈ (restrictedRoots a R).erase 0, X.χ α ≠ 0) →
        X.arthurWeightedJ J Q C m ω f = 0)

end Langlands.TraceFormula.Local
