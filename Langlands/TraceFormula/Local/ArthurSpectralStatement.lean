import Langlands.TraceFormula.Local.ArthurWeighted

/-! # Evaluation at zero of the Arthur corrections for a twisted Levi -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open GMFamily LocalField Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- Under the projected coroot condition, the same scalar coefficients work for
every perturbation and every larger Levi. The regular spectral limit exists and
has a finite expansion in products of logarithms with Gram volume coefficients. -/
def ArthurSpectralStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T]
    (X : ArthurData θ τ R a T) {p : rationalPoints M} (J : X.A.Jordan p)
    (Q : ArthurCorrection J R a),
    (∀ β ∈ Q.roots, ∃ c : ℝ, restrictedRoot a (Q.coroot β) = c • restrictedRoot a β) →
    ∃ q : a → ℝ,
      (∀ α, projectedRho a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β) α =
        q α • α) ∧
      ∀ (t : Torus F T) (L : leviSpaces R a),
        let U := R.filter fun β => restrictedRoot L.val β = 0
        let r := X.arthurFamily Q t
        let b := perturbationBase a F X.χ t
        let n := Module.finrank ℝ a - Module.finrank ℝ L.val
        IsFamily U a r ∧
        (𝓝[weightRegular U a] 0).NeBot ∧
        Tendsto (cM U a r) (𝓝[weightRegular U a] 0) (𝓝 (leviCorrection R a L.val r)) ∧
        leviCorrection R a L.val r =
          ∑ B ∈ ((restrictedRoots a U).erase 0).powersetCard n,
            (gramVolume (fun α : B => (α : a)) : ℂ) *
              ∏ α ∈ B, ((q α * Real.log (b α) / 2 : ℝ) : ℂ)

end Langlands.TraceFormula.Local
