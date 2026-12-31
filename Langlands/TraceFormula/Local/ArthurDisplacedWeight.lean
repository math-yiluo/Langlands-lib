import Langlands.TraceFormula.Local.ArthurWeighted

/-! # The corrected weight in the displaced integral -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local.ArthurData

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
  {T : Type} [Fintype T] (X : ArthurData θ τ R a T) {p : rationalPoints M} (J : X.A.Jordan p)

/-- Combine all the Levi weights at one group element using the coefficients at zero. -/
def correctedWeight (Q : ArthurCorrection J R a) (t : Torus F T) (g : rationalPoints G) : ℂ :=
  ∑ L : leviSpaces R a, leviCorrection R a L.val (X.arthurFamily Q t) * (X.weight L g : ℂ)

/-- Evaluate the corrected weight at the conjugator for an orbit point `r`
and a radical element `x`, followed by the outer translate `y`. -/
def displacedWeight (Q : ArthurCorrection J R a) (t : Torus F T) (r : rationalPoints G)
    (x : (X.A.parabolic X.A.base).chart.U.subgroupOf (neutralPoints J.ambient.i))
    (y : rationalPoints G) : ℂ :=
  let K := neutralPoints J.ambient.i
  let U := (X.A.parabolic X.A.base).chart.U.subgroupOf K
  let z : U.map K.subtype := ⟨x.val.val, x.val, x.property, rfl⟩
  let b := (X.A.parabolic X.A.base).chart.i (X.cen t)
  X.correctedWeight J Q t (ArthurRho.conjugator (U.map K.subtype) b r z * y)

end Langlands.TraceFormula.Local.ArthurData
