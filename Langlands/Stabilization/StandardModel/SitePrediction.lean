import Langlands.Stabilization.StandardModel.EmbeddedPrincipal
import Langlands.Stabilization.StandardModel.SiteEmbedded

/-! # The stable prediction at the principal datum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.StandardModel
open Langlands.Global Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Endoscopy.Rigid.Global
  Global Global.HeckeData Coefficient ParameterImage LocalSign FibreComparison EmbeddedPrincipal
  LevelSums
universe v r l
namespace SitePrediction

variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,v,0}) (τ : Sigma)
    {O : Type} [Group O] (H : Subgroup O)

/-- Stable multiplicity prediction for the ambient parameter at an ordinary site. -/
def form : Z.D.symmetric σ →ₗ[ℂ] ℂ :=
  ((H.index : ℂ) * ((Nat.card ψ.Components : ℂ)⁻¹ * τ (neutral X.barred.group) *
    (((ha X.roots).1.exists.choose ψ.s : ℤ) : ℂ))) • X.endo hs 1

end SitePrediction

/-- The principal part of the sum over pairs has coefficient one and equals the
ambient stable prediction, including when the principal class is absent. -/
def SitePredictionStatement : Prop :=
  ParameterImageStatement.{0,v,0} → OrbitComponentsStatement → EmbeddedPrincipalStatement.{0,v} →
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} {X : ComponentForms ψ Z.D σ p}
    {T : Fibres X} {hs : FinitePlaceProductStatement} {ha : AdjointSignStatement.{0,v,0}}
    {U : LocalSign.Values.{0,r} F} {a : Maps U P} (R : SiteEmbedded.Realization (Z := Z) X T hs ha U a)
    (τ : Sigma), SigmaSupport τ → SigmaQuotient τ →
    (∀ y, Principal R.family y →
      (Nat.card (R.orbits y).Z : ℂ)⁻¹ * (Nat.card (R.orbits y).Out : ℂ)⁻¹ = 1) ∧
    ∀ {O : Type} [Group O] (H : Subgroup O) {A : Type l} [Fintype A] (e : A ≃ (O ⧸ H))
      (f : Z.D.symmetric σ),
      SitePrediction.form (Z := Z) X hs ha τ H f =
        ∑ p : Pairs A R.orbits with Principal R.family p.2.1,
          expected R.orbits τ R.sign ((R.toOrbits H e).value f) p.2.1

end Langlands.Stabilization.StandardModel
