import Langlands.TraceFormula.TwistedDiscrete.AdjacentBounds
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero
import Langlands.Global.AdelicIntertwiningParameterShift
import Mathlib.Analysis.Analytic.Basic

/-! # The single coordinate of an adjacent standard intertwiner -/

noncomputable section

open CategoryTheory AlgebraicGeometry Module Filter
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Global Langlands.Global.AdelicGroupPoints ProperLevi

namespace ProperLevi.InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X Y : InducingParabolic D M)
  {H : Type*} [AddCommGroup H] [Module ℝ H]
  (C : (H →ₗ[ℝ] ℂ) →ₗ[ℂ] ComplexCharacterParameter F X.P)

/-- The shifts perpendicular to `v` lift to parameters of a common overgroup. -/
structure WallChart (v : H) : Prop where
  compatible : X.Compatible Y
  levi : IsRationalLeviSubgroup Y.l
  weyl : IsWeylConjugation X.p X.l Y.p Y.l 1 (𝟙 M)
  unipotent : IsUnipotent Y.U
  imaginary : ∀ z : H →ₗ[ℝ] ℂ, (∀ x, (z x).re = 0) → C z ∈ Set.range (imaginaryParameter F X.P)
  lifts : ∃ (R : GroupScheme (Spec (CommRingCat.of F))) (hR : IsAffine R.X.left)
    (p : R ⟶ G) (hp : IsClosedImmersion p.hom.hom.left) (i : X.P ⟶ R) (j : Y.P ⟶ R),
    letI := hR
    letI := hp
    i ≫ p = X.p ∧ j ≫ p = Y.p ∧ IsIwasawaCompact p D.K ∧
    ∀ z : H →ₗ[ℝ] ℂ, z v = 0 → C z ∈ Set.range (parameterRestrict i)

/-- A standard block in a common parameter chart. One expansion per input vector
represents its image at all imaginary parameters. -/
structure StandardBlock {I : Type*} [Fintype I] (d : Basis I ℝ H)
    {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (iU : U →ₗᵢ[ℂ] X.Space) (iV : V →ₗᵢ[ℂ] Y.Space)
    (T : (H →ₗ[ℝ] ℂ) → U →L[ℂ] V) : Prop where
  analytic : ∀ z : H →ₗ[ℝ] ℂ, (∀ x, (z x).re = 0) →
    AnalyticAt ℂ (fun x : I → ℂ => T (z + d.constr ℝ x)) 0
  represents : ∀ h : U, ∃ (f : AdelicGroupPoints F G → ℂ) (m : ℕ)
    (ψ : Fin m → AdelicGroupPoints F G → ℂ)
    (c : Fin m → ComplexCharacterParameter F X.P → ℂ) (Ω : Set (ComplexCharacterParameter F X.P)),
    X.IsForm f ∧ X.Represents (iU h) f ∧ X.Expansion Y f ψ c Ω ∧
    ∀ z : H →ₗ[ℝ] ℂ, (∀ x, (z x).re = 0) →
      Y.Represents (iV (T z h)) (fun g => ∑ k, c k (C z) * ψ k g)

end ProperLevi.InducingParabolic

/-- The regular germ factors through evaluation on the wall vector. All directions
pairing to one give the same complex derivative. -/
def AdjacentRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X Y : InducingParabolic D M)
    {H I : Type*} [AddCommGroup H] [Module ℝ H] [Fintype I] (d : Basis I ℝ H)
    (C : (H →ₗ[ℝ] ℂ) →ₗ[ℂ] ComplexCharacterParameter F X.P) (v : H),
    X.WallChart Y C v → ∀ (ω : H →ₗ[ℝ] ℂ), ω v = 1 → (∀ x, (ω x).im = 0) →
    ∀ {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (iU : U →ₗᵢ[ℂ] X.Space) (iV : V →ₗᵢ[ℂ] Y.Space)
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (T : (H →ₗ[ℝ] ℂ) → U →L[ℂ] V),
    X.StandardBlock Y C d iU iV T →
    let Φ := fun s : ℂ => T (s • ω)
    (∀ z : H →ₗ[ℝ] ℂ, (∀ x, (z x).re = 0) →
      AnalyticAt ℂ Φ (z v) ∧
      (∀ᶠ x : I → ℂ in 𝓝 0, T (z + d.constr ℝ x) = Φ ((z + d.constr ℝ x) v)) ∧
      ∀ ξ : H →ₗ[ℝ] ℂ, ξ v = 1 →
        HasDerivAt (fun u : ℂ => T (z + u • ξ)) (deriv Φ (z v)) 0) ∧
    Continuous (adjacentNorm Φ) ∧ Measurable (adjacentNorm Φ)

end Langlands.TraceFormula.TwistedDiscrete
