import Langlands.TraceFormula.Local.ArthurDisplacedDescentStatement

/-! # Uniform support for the test in displaced Arthur descent -/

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

set_option maxHeartbeats 1600000 in
/-- The fixed test factor has a uniform bound and a common compact cutoff in
unipotent orbit and radical coordinates for translates in a compact set. -/
def ArthurDisplacedSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T), X.HasAdjointWeights →
    ∀ {p : rationalPoints M} (J : X.A.Jordan p) (C : PointCentralizer τ p),
    ∀ {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure] (m : OrbitMeasure dg (X.stabilizer C)),
    let Z := X.stabilizer C
    let H := X.stabilizer (PointCentralizer.ofSemisimple J.levi)
    let K := neutralPoints J.ambient.i
    let U := (X.A.parabolic X.A.base).chart.U.subgroupOf K
    let i := (X.A.parabolic X.A.base).chart.i
    let u₀ := i (rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u)
    ∀ (zh : Z ≤ H) (dh : Measure H) [dh.IsHaarMeasure]
      (m₁ : OrbitMeasure dh (Z.subgroupOf H)),
    MeasurePreserving (Subgroup.subgroupOfEquivOfLe zh) m₁.dh m.dh →
    ∀ ω : rationalPoints G →* ℂˣ, Continuous (fun g => (ω g : ℂ)) →
    ∀ (f : SchwartzBruhat (rationalPoints G)) (Y : Set (rationalPoints G)), IsCompact Y →
    ∃ (S : Set (rationalPoints G)) (D : Set U) (b : ℝ),
      IsCompact S ∧ IsCompact D ∧ 0 ≤ b ∧
      ∀ A : LeftQuotient (Z.subgroupOf H) → H,
      Measurable A → Function.RightInverse A (leftQuotientMap _) →
      let r := fun v => (A v).val⁻¹ * u₀ * (A v).val
      let V := fun v (x : U) y => if Z ≤ ω.ker then
          (ω (A v).val : ℂ) * f ((rationalTwist θ).conj y ((r v * x.val.val) * X.A.point J.s))
        else 0
      m₁.ν (r ⁻¹' S) ≠ ⊤ ∧
      ∀ (dn : Measure U) [dn.IsHaarMeasure],
        (m₁.ν.prod dn) ((r ⁻¹' S) ×ˢ D) ≠ ⊤ ∧
        ∀ y ∈ Y,
          (∀ v x, V v x y ≠ 0 → r v ∈ S ∧ x ∈ D) ∧
          (∀ v x, ‖V v x y‖ ≤ b) ∧
          Integrable (fun z => V z.1 z.2 y) (m₁.ν.prod dn)

end Langlands.TraceFormula.Local
