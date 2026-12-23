import Langlands.Stabilization.Vanishing.GlobalLevi

/-! # The global endoscopic forms with transfer from the inner form -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}
  {D : LeviDatum ζ V r} {J : SourceTests S ζ V} {T : GeometricTests ζ V} {C : ZCover S}
  {P : Marking D J C} {α : Type}

/-- Stable weighted forms supplied by induction for the auxiliary inclusions
`P.aux x`. Only elliptic relevant parameters require a stable form. -/
structure StableInduction (P : Marking D J C) (α : Type) where
  transfer : ∀ x ∈ P.support, ∀ h, (P.family x).Transfer h
  stable : ∀ x hx h, α → ((transfer x hx h).tests.space ⧸ (transfer x hx h).stablyNull) →ₗ[ℂ] ℂ

namespace StableInduction
variable (B : StableInduction P α)

/-- One summand with its endoscopic coefficient. Use zero at irrelevant
data and extend by zero away from the finite elliptic set. -/
def summand (a : α) (x : P.params.Lift) : J.Test →ₗ[ℂ] ℂ :=
  if hx : x ∈ P.support then
    if h : (P.family x).group.IsRelevant then
      (P.weight x : ℂ) • (B.stable x hx h a).comp (B.transfer x hx h).toStable
    else 0
  else 0

/-- The finite sum, evaluated before restriction to the height domain. -/
def total (a : α) : J.Test →ₗ[ℂ] ℂ := ∑ x ∈ P.support, B.summand a x

/-- Evaluate the sum at a linear extension of a test on the height domain. -/
def form (H : GlobalTests J T) (a : α) : T.space →ₗ[ℂ] ℂ := (B.total a).comp H.extend

end StableInduction

abbrev GeometricInduction (P : Marking D J C) := StableInduction P ↥D.indices.geometric.Δ
abbrev SpectralInduction (P : Marking D J C) := StableInduction P ↥D.indices.spectral.Φ

/-- Arthur, *A stable trace formula I*, (9.1). -/
def geometricForm (H : GlobalTests J T) (B : GeometricInduction P)
    (σ : ↥D.indices.geometric.Δ) : T.space →ₗ[ℂ] ℂ := B.form H σ

/-- Arthur, *A stable trace formula I*, (9.15). -/
def spectralForm (H : GlobalTests J T) (B : SpectralInduction P)
    (ψ : ↥D.indices.spectral.Φ) : T.space →ₗ[ℂ] ℂ := B.form H ψ

end Langlands.Stabilization.Vanishing
