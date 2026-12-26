import Langlands.TraceFormula.Local.ArthurWeighted

/-! # Recovery of the equisingular integral from Arthur's limit

Mœglin–Waldspurger II.1.2, p. 186: when `M_γ = G_γ`, Arthur's limit of the
perturbation sum II.1.2(2) is the weighted orbital integral of the first case. -/

noncomputable section

set_option autoImplicit false

open Classical
open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis GMFamily LocalField
open Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

/-- Uniform domination of the weights along the perturbations: for every compact set
`K` of `G(F)` one integrable function on `M_γ(F)\G(F)` bounds `|ω(x)| |v_L(x)|`, for
every Levi space `L` and every `t` near `1` off the root walls, at every `x` that
carries the perturbed point `cen t · γ` into `K` by twisted conjugation. -/
def ArthurData.PerturbedDomination {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T) (ω : rationalPoints G →* ℂˣ)
    {p : rationalPoints M} (C : PointCentralizer τ p)
    (ν : Measure (LeftQuotient (X.stabilizer C))) : Prop :=
  ∀ K : Set (rationalPoints G), IsCompact K →
    ∃ Φ : LeftQuotient (X.stabilizer C) → ℝ, (∀ q, 0 ≤ Φ q) ∧ Integrable Φ ν ∧
      ∀ᶠ t in 𝓝[offRootWalls R a F X.χ] (1 : Torus F T),
        ∀ (L : leviSpaces R a) (x : rationalPoints G),
          (rationalTwist θ).conj x (X.A.point (X.cen t * p)) ∈ K →
            ‖(ω x : ℂ)‖ * |X.weight L x| ≤ Φ (leftQuotientMap _ x)

/-- Recovery of `equisingularJ` (MW II.1.2). Let `γ = p` have full ambient twisted
centralizer model `B` with `G_γ ⊆ M` (`EquisingularAt`), whose neutral rational points
are those of the Levi centralizer model `C`, and assume the rank-one data `Q` have no
roots. Then:

* the perturbation sum is the single term of the Levi space `a` itself, and at `t = 1`
  it is `equisingularJ` for the Euclidean volume and the same measures;
* if every nonzero restricted root is a nonzero character `χ_α`, `ω` is continuous, the
  weights are measurable, the discriminant `D(aη)^{1/2}` tends to `D(η)^{1/2}` and
  `PerturbedDomination` holds, the sum tends to `equisingularJ` as `t → 1` off the root
  walls, and `arthurWeightedJ` equals `equisingularJ`. -/
def ArthurRecoveryStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
    {p : rationalPoints M} (J : X.A.Jordan p) (Q : ArthurCorrection J R a)
    (C : PointCentralizer τ p) (B : PointCentralizer θ (X.A.point p))
    (hs : X.A.EquisingularAt B) (h : neutralPoints B.i = X.stabilizer C)
    (ω : rationalPoints G →* ℂˣ),
    Q.roots = ∅ →
    (∀ {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
      (m : OrbitMeasure dg (X.stabilizer C)) (f : SchwartzBruhat (rationalPoints G)),
      (∃ L : leviSpaces R a, L.val = a ∧
        ∀ t, X.arthurSum J Q C m ω f t = X.perturbedJ J C m ω f t L) ∧
      X.arthurSum J Q C m ω f 1 = X.A.equisingularJ volume J B hs (h ▸ m) ω f) ∧
    ((∀ α ∈ (restrictedRoots a R).erase 0, X.χ α ≠ 0) →
      Continuous (fun g => (ω g : ℂ)) →
      (∀ L, Measurable (X.quotientWeight C L)) →
      Tendsto (fun t => sqrtDiscriminant θ (X.A.point (X.cen t * J.s)))
        (𝓝[offRootWalls R a F X.χ] (1 : Torus F T))
        (𝓝 (sqrtDiscriminant θ (X.A.point J.s))) →
      ∀ {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
        (m : OrbitMeasure dg (X.stabilizer C)),
        X.PerturbedDomination ω C m.ν →
        ∀ f : SchwartzBruhat (rationalPoints G),
          Tendsto (X.arthurSum J Q C m ω f) (𝓝[offRootWalls R a F X.χ] (1 : Torus F T))
            (𝓝 (X.A.equisingularJ volume J B hs (h ▸ m) ω f)) ∧
          X.arthurWeightedJ J Q C m ω f = X.A.equisingularJ volume J B hs (h ▸ m) ω f)

end Langlands.TraceFormula.Local
