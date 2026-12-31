import Langlands.TraceFormula.Local.ArthurDisplacedWeight
import Langlands.TraceFormula.Local.ArthurTermsStatement

/-! # Arthur's perturbation sum on fixed compact supports -/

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

set_option maxHeartbeats 2200000 in
/-- On a fixed finite family of translates the displaced weight is the only
varying factor, and the fixed factors have a common bound and compact cutoff. -/
def ArthurCompactDescentStatement : Prop :=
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
    ∀ {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure] (m : OrbitMeasure dg (X.stabilizer C)),
    let Z := X.stabilizer C
    let H := X.stabilizer (PointCentralizer.ofSemisimple J.levi)
    let K := neutralPoints J.ambient.i
    let P := X.A.parabolic X.A.base
    let U := P.chart.U.subgroupOf K
    let i := (X.A.parabolic X.A.base).chart.i
    let u₀ := i (rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u)
    let l := 𝓝[offRootWalls R a F X.χ] (1 : Torus F T)
    l.NeBot ∧
    ∃ (zh : Z ≤ H) (dh : Measure H) (m₁ : OrbitMeasure dh (Z.subgroupOf H)),
      dh.IsHaarMeasure ∧ dh.IsMulRightInvariant ∧
      MeasurePreserving (Subgroup.subgroupOfEquivOfLe zh) m₁.dh m.dh ∧
      (∃ A : LeftQuotient (Z.subgroupOf H) → H,
        Measurable A ∧ Function.RightInverse A (leftQuotientMap _)) ∧
      IsClosed (U : Set K) ∧
      ∀ (dn : Measure U) [dn.IsHaarMeasure] (ω : rationalPoints G →* ℂˣ),
      Continuous (fun g => (ω g : ℂ)) → ∀ f : SchwartzBruhat (rationalPoints G),
      ∃ (N : ℕ) (Y : Fin N → rationalPoints G) (mass : Fin N → ℝ),
      (∀ i, 0 < mass i) ∧
      ∃ (S : Set (rationalPoints G)) (D : Set U) (b : ℝ),
        IsCompact S ∧ IsCompact D ∧ 0 ≤ b ∧
        ∀ A : LeftQuotient (Z.subgroupOf H) → H,
        Measurable A → Function.RightInverse A (leftQuotientMap _) →
        let r := fun v => (A v).val⁻¹ * u₀ * (A v).val
        let V := fun v (x : U) y => if Z ≤ ω.ker then
            (ω (A v).val : ℂ) * f ((rationalTwist θ).conj y ((r v * x.val.val) * X.A.point J.s))
          else 0
        m₁.ν (r ⁻¹' S) ≠ ⊤ ∧
        (m₁.ν.prod dn) ((r ⁻¹' S) ×ˢ D) ≠ ⊤ ∧
        (∀ j, (∀ v x, V v x (Y j) ≠ 0 → r v ∈ S ∧ x ∈ D) ∧
          (∀ v x, ‖V v x (Y j)‖ ≤ b) ∧
          Integrable (fun z => V z.1 z.2 (Y j)) (m₁.ν.prod dn)) ∧
        ∀ᶠ t in l,
          let W := fun v x y => X.displacedWeight J Q t (r v) x y
          (∀ j, Integrable (fun z => W z.1 z.2 (Y j) * V z.1 z.2 (Y j)) (m₁.ν.prod dn)) ∧
          X.arthurSum J Q C m ω f t = sqrtDiscriminant θ (X.A.point J.s) *
            ∑ j, (mass j : ℂ) * (ω (Y j) : ℂ) *
              ∫ z, W z.1 z.2 (Y j) * V z.1 z.2 (Y j) ∂m₁.ν.prod dn

end Langlands.TraceFormula.Local
