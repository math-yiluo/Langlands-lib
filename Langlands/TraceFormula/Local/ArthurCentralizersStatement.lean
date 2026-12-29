import Langlands.TraceFormula.Local.ArthurWeighted

/-! # The centralizer chain for the three integrations in Arthur's descent -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

/-- The neutral centralizers of `p` in the Levi and of the semisimple part
in the Levi and in the ambient group form a closed chain. The two intermediate
groups admit two-sided Haar measures. Conjugation in the two inner variables
separates the perturbed unipotent factor from the semisimple point. -/
def ArthurCentralizersStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
    {p : rationalPoints M} (J : X.A.Jordan p) (C : PointCentralizer τ p),
    let Z := X.stabilizer C
    let H := X.stabilizer (PointCentralizer.ofSemisimple J.levi)
    let K := neutralPoints J.ambient.i
    let i := (X.A.parabolic X.A.base).chart.i
    let u₀ := i (rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u)
    Z ≤ H ∧ H ≤ K ∧ IsClosed (Z : Set (rationalPoints G)) ∧
    IsClosed (H : Set (rationalPoints G)) ∧ IsClosed (K : Set (rationalPoints G)) ∧
    (∃ dh : Measure H, dh.IsHaarMeasure ∧ dh.IsMulRightInvariant) ∧
    (∃ dk : Measure K, dk.IsHaarMeasure ∧ dk.IsMulRightInvariant) ∧
    u₀ ∈ H ∧
    ∀ (h : H) (x : K) (y : rationalPoints G),
      (∀ L : leviSpaces R a, X.weight L (h.val * (x.val * y)) = X.weight L (x.val * y)) ∧
      ∀ t : Torus F T, (rationalTwist θ).conj (h.val * (x.val * y)) (X.A.point (X.cen t * p)) =
        (rationalTwist θ).conj y
          ((x.val⁻¹ * (i (X.cen t) * (h.val⁻¹ * u₀ * h.val)) * x.val) * X.A.point J.s)

end Langlands.TraceFormula.Local
