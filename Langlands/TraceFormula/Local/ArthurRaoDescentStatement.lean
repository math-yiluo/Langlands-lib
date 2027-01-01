import Langlands.TraceFormula.Local.ArthurRaoStatement
import Langlands.TraceFormula.Local.ArthurDisplacedWeight
import Langlands.TraceFormula.Local.ArthurTermsStatement

/-! # Polynomial orbit coordinates in the compact Arthur sum -/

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
/-- A finite sum of fixed integrals in polynomial unipotent coordinates and the
radical, with the full displaced weight as the only varying factor. -/
def ArthurRaoDescentStatement : Prop :=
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
    let j := identityComponentι J.levi.Z ≫ J.levi.i
    letI : MeasurableSpace F := borel F
    l.NeBot ∧ IsClosed (U : Set K) ∧
    ∃ (α : Type) (_ : Fintype α) (O : Set (α → F)) (D : MvPolynomial α F)
      (L : (α → F) → rationalPoints (identityComponent J.levi.Z))
      (B : (α → F) → H) (dx : Measure (α → F)),
      IsOpen O ∧ (∃ z ∈ O, MvPolynomial.eval z D ≠ 0) ∧
      IsClosedEmbedding (fun z => i (rationalPoints.map j (L z))) ∧
      (∀ (n : ℕ) (ρ : MatrixRepresentation (identityComponent J.levi.Z) (Fin n)),
        ∃ d : Matrix (Fin n) (Fin n) (MvPolynomial α F), ∀ z a b,
          ρ.rationalMatrix (L z) a b = MvPolynomial.eval z (d a b)) ∧
      Measurable B ∧ (∀ z ∈ O, (B z).val⁻¹ * u₀ * (B z).val = i (rationalPoints.map j (L z))) ∧
      dx.IsAddHaarMeasure ∧
      let ν := dx.withDensity (Unramified.raoDensity O D)
      ∀ (dn : Measure U) [dn.IsHaarMeasure] (ω : rationalPoints G →* ℂˣ),
      Continuous (fun g => (ω g : ℂ)) → ∀ f : SchwartzBruhat (rationalPoints G),
      ∃ (I : Type) (_ : Fintype I) (Y : I → rationalPoints G) (mass : I → ℝ)
        (q h : I → H), (∀ k, 0 < mass k) ∧ (∀ k, (q k).val⁻¹ * u₀ * (q k).val = u₀) ∧
        let r := fun k z => (h k).val⁻¹ * i (rationalPoints.map j (L z)) * (h k).val
        let V := fun k (z : α → F) (x : U) => if z ∈ O ∧ Z ≤ ω.ker then
            (ω ((q k).val * ((B z).val * (h k).val)) : ℂ) *
              f ((rationalTwist θ).conj (Y k) ((r k z * x.val.val) * X.A.point J.s))
          else 0
        (∀ k, Measurable (Function.uncurry (V k)) ∧ HasCompactSupport (Function.uncurry (V k)) ∧
          ∃ b : ℝ, ∀ z x, ‖V k z x‖ ≤ b) ∧
        ∀ᶠ t in l,
          let W := fun k z x => X.displacedWeight J Q t (r k z) x (Y k)
          (∀ k, Integrable (fun z => W k z.1 z.2 * V k z.1 z.2) (ν.prod dn)) ∧
          X.arthurSum J Q C m ω f t = sqrtDiscriminant θ (X.A.point J.s) *
            ∑ k, (mass k : ℂ) * (ω (Y k) : ℂ) *
              ∫ z, W k z.1 z.2 * V k z.1 z.2 ∂ν.prod dn

end Langlands.TraceFormula.Local
