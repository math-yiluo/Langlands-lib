import Langlands.TraceFormula.Local.ArthurDisplacedWeight

/-! # A polynomial for the corrected weight in shifted height coordinates -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

set_option maxHeartbeats 900000 in
/-- A fixed polynomial of degree at most the relative rank computes the full
corrected weight from affine coordinates of the shifted heights. The heights
may be translated by a common vector at each evaluation. -/
def ArthurPolynomialWeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
    {p : rationalPoints M} (J : X.A.Jordan p) (Q : ArthurCorrection J R a),
    let σ := projectedRho a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β)
    (∀ α ∈ restrictedRoots a R, α ≠ 0 → ∃ r : ℝ, σ α = r • α) →
    ∀ (Ω : Type) [Fintype Ω] (U : Finset E → a) (Y : Finset E → Ω → a),
    ∃ f : MvPolynomial Ω ℂ, f.totalDegree ≤ Module.finrank ℝ (relativeSpace R a) ∧
    ∀ (g : rationalPoints G) (H : Finset E → a),
      (∃ z : a, ∀ P : parabolics R a, H P.val =
        z + Submodule.inclusion inf_le_left (X.A.height P g)) →
      (∀ L : leviSpaces R a, L.val ≠ a → ∃ z : L.val, ∀ S : parabolics R L.val,
        ∀ P ∈ parabolics R a, S.val ⊆ P →
          L.val.orthogonalProjectionOnto (H P : E) =
            z + Submodule.inclusion inf_le_left ((X.larger L).heights.height S g)) →
      ∀ (t : Torus F T) (x : Ω → ℝ),
        (∃ z : a, ∀ P ∈ parabolics R a,
          H P - (∑ α ∈ restrictedRoots a P,
            (Real.log (perturbationBase a F X.χ t α) / 2) • σ α) =
              z + (U P + ∑ ω, x ω • Y P ω)) →
        X.correctedWeight J Q t g = MvPolynomial.eval (fun ω => (x ω : ℂ)) f

end Langlands.TraceFormula.Local

#check Langlands.TraceFormula.Local.ArthurPolynomialWeightStatement
