import Langlands.TraceFormula.Local.ArthurPositionStatement

/-! # The character-weighted unipotent orbital integral in Arthur descent -/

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

set_option maxHeartbeats 1000000 in
/-- The inner orbital integral is absolutely convergent for each pair of
translations of the test. It is locally constant in the translations, with
character equivariance under the semisimple centralizer in the Levi. -/
def ArthurUnipotentStatement : Prop :=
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
    let i := (X.A.parabolic X.A.base).chart.i
    let u₀ := i (rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u)
    ∀ (zh : Z ≤ H) (dh : Measure H) [dh.IsHaarMeasure]
      (m₁ : OrbitMeasure dh (Z.subgroupOf H)),
    MeasurePreserving (Subgroup.subgroupOfEquivOfLe zh) m₁.dh m.dh →
    ∀ A : LeftQuotient (Z.subgroupOf H) → H,
    Measurable A → Function.RightInverse A (leftQuotientMap _) →
    let U := fun v => (A v).val⁻¹ * u₀ * (A v).val
    (∀ h : H, U (leftQuotientMap _ h) = h.val⁻¹ * u₀ * h.val) ∧
    (∀ S : Set (rationalPoints G), IsCompact S → m₁.ν (U ⁻¹' S) ≠ ⊤) ∧
    ∀ ω : rationalPoints G →* ℂˣ, Continuous (fun g => (ω g : ℂ)) →
    ∀ f : SchwartzBruhat (rationalPoints G),
      let V := fun (r s : rationalPoints G) v => if Z ≤ ω.ker then
        (ω (A v).val : ℂ) * f (r * U v * s) else 0
      let I := fun r s => ∫ v, V r s v ∂m₁.ν
      (∀ r s, Integrable (V r s) m₁.ν) ∧
      IsLocallyConstant (fun rs : rationalPoints G × rationalPoints G => I rs.1 rs.2) ∧
      (∀ (h : H) r s, (ω h.val : ℂ) * I (r * h.val⁻¹) (h.val * s) = I r s) ∧
      ∀ (h : H) r s, V r s (leftQuotientMap _ h) = if Z ≤ ω.ker then
        (ω h.val : ℂ) * f (r * (h.val⁻¹ * u₀ * h.val) * s) else 0

end Langlands.TraceFormula.Local
