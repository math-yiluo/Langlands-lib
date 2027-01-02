import Langlands.TraceFormula.Local.ArthurRaoDescentStatement
import Langlands.TraceFormula.Local.ArthurConjugatorStatement

/-! # Affine integration with polynomial conjugator coordinates -/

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
/-- In affine coordinates the variable factor of each integral is the corrected
weight at a polynomially parametrized radical element times a fixed translate.
The only extra parameters of the polynomials are inverse root characters and
reciprocals of one minus these characters. -/
def ArthurAffineDescentStatement : Prop :=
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
    let K := neutralPoints J.ambient.i
    let U := (X.A.parabolic X.A.base).chart.U.subgroupOf K
    let I := ((restrictedRoots a R).erase 0).image X.χ
    let c := fun t : Torus F T => fun β : I => (eval β.val t : F)⁻¹
    let l := 𝓝[offRootWalls R a F X.χ] (1 : Torus F T)
    letI : MeasurableSpace F := borel F
    l.NeBot ∧
    ∃ (α : Type) (_ : Fintype α) (d : ℕ) (D : (Fin d → F) ≃ₜ U)
      (dz : Measure (α ⊕ Fin d → F)), dz.IsAddHaarMeasure ∧
      (∀ x, D (-x) = (D x)⁻¹) ∧
      (∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
        ∃ P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) F), ∀ x i k,
          ρ.rationalMatrix (D x).val.val i k = MvPolynomial.eval x (P i k)) ∧
      ∀ (ω : rationalPoints G →* ℂˣ), Continuous (fun g => (ω g : ℂ)) →
      ∀ f : SchwartzBruhat (rationalPoints G),
      ∃ (Λ : Type) (_ : Fintype Λ) (Y : Λ → rationalPoints G)
        (φ : Λ → (α ⊕ Fin d → F) → ℂ)
        (q : Λ → Fin d → MvPolynomial ((↥I ⊕ ↥I) ⊕ (α ⊕ Fin d)) F),
        (∀ k, Measurable (φ k) ∧ HasCompactSupport (φ k) ∧ ∃ b : ℝ, ∀ z, ‖φ k z‖ ≤ b) ∧
        ∀ᶠ t in l,
          let v := fun k z i => MvPolynomial.eval
            (Sum.elim (Sum.elim (c t) (fun β => (1 - c t β)⁻¹)) z) (q k i)
          let W := fun k z => X.correctedWeight J Q t ((D (v k z)).val.val * Y k)
          (∀ k, Integrable (fun z => φ k z * W k z) dz) ∧
          X.arthurSum J Q C m ω f t = ∑ k, ∫ z, φ k z * W k z ∂dz

end Langlands.TraceFormula.Local
