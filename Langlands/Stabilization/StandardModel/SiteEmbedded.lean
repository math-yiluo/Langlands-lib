import Langlands.Stabilization.StandardModel.EmbeddedClasses
import Langlands.Stabilization.StandardModel.SiteOrbits

/-! # Ordinary site terms on the embedded endoscopic parameters -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.StandardModel
open Langlands.Global Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Endoscopy.Rigid.Global
  Global Global.HeckeData Coefficient ParameterImage ParameterDatum LocalSign DatumSign
  EllipticClasses EndoscopicRegrouping FibreComparison EmbeddedClasses
universe v r l
namespace SiteEmbedded
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,v,0})
    (U : Values.{0,r} F) (a : Maps U P)

/-- Root numbers on the chosen lift, with the same local prescription as on the ambient parameter. -/
structure Signed {t : ψ.centralizer} (d : Entry X.barred t) where
  basis : (lift d.D ψ d.lands).AdjointBasis
  roots : RootNumbers basis F
  uses : Uses U a roots
  restriction : EndoscopicSign.Restriction X.roots roots (ψ.distinguished * t)
  sign : (ha roots).1.exists.choose (lift d.D ψ d.lands).s = (ha X.roots).1.exists.choose (ψ.proj t)

/-- One family for the outer orbits, sign calculation and splitting into connected classes. -/
structure Realization where
  family : EmbeddedClasses.Family X.barred
  matching : SiteOrbits.Matching.{v,0,0,r} (Z := Z) X T hs ha
    (fun y => X.barred.proj (family.t y)) family.orbitDatum
  signed : ∀ y, Signed (Z := Z) X ha U a (family.entry y)

variable {X T hs ha U a}

/-- The orbit groups and the stable terms use the same embedded representatives. -/
def Realization.orbits (R : Realization (Z := Z) X T hs ha U a) (y : R.family.Y) :
    Orbit.{0} ψ.Components :=
  (R.family.orbitDatum y).orbit (ψ.barredEquiv X.barred) (R.matching.indices y)

/-- A sign indexed by the component before translation. -/
def Realization.sign (R : Realization (Z := Z) X T hs ha U a) (y : R.family.Y) : ℂ :=
  (((ha X.roots).1.exists.choose
    (SiteOrbits.label (Z := Z) X (fun z => X.barred.proj (R.family.t z)) y) : ℤ) : ℂ)

/-- Read off the factors used in `LevelResolution.Transferred` from the embedded datum and lift. -/
def Realization.Factors (R : Realization (Z := Z) X T hs ha U a) : Prop :=
  ∀ y, let d := R.family.entry y
    let φ := lift d.D ψ d.lands
    let o := R.orbits y
    (Nat.card o.Z : ℂ)⁻¹ * (Nat.card o.Out : ℂ)⁻¹ =
      (barredCentreOrder d.D : ℂ)⁻¹ * (barredAutOrder d.D : ℂ)⁻¹ ∧
    Nat.card o.outer = Nat.card (outerStabilizer d.D φ) ∧
    ∀ (τ : Sigma) (b : R.family.Y → ℂ), LevelSums.expected R.orbits τ R.sign b y =
      (Nat.card φ.Components : ℂ)⁻¹ * τ (neutral d.comparison.barred.group) *
        (((ha (R.signed y).roots).1.exists.choose φ.s : ℤ) : ℂ) * b y

/-- Insert the chosen ambient lifts in the site comparison. -/
def Realization.toOrbits (R : Realization (Z := Z) X T hs ha U a)
    {O : Type} [Group O] (H : Subgroup O) {A : Type l} [Fintype A] (e : A ≃ (O ⧸ H)) :
    SiteRegroup.Orbits.{v,l,0,0,r} (Z := Z) X T hs ha H :=
  SiteOrbits.toOrbits (Z := Z) X T hs ha _ R.family.orbitDatum R.matching H e

end SiteEmbedded

/-- Construct the site orbits together with the individual lifted sign and coefficient formulas. -/
def SiteEmbeddedStatement : Prop :=
  EmbeddedClassesStatement.{0,v} → EllipticClassesStatement.{0} → DatumStabilizerStatement.{0,v} →
  EmbeddedOrbitStatement.{0,v} → EmbeddedQuotientStatement.{0,v} →
  SiteOrbitsStatement.{v,0,0,r} → EllipticDatumStatement.{0,v,r} →
  ParameterImageStatement.{0,v,0} → ParameterDatumStatement.{0,v} → DatumSignStatement.{0,v,0} →
  LocalSignRestrictionStatement.{0,v,0,0,r} → FixedSignStatement.{0,v,0,0} →
  TensorTypesStatement.{v} → TensorMultiplicityStatement.{v} → AdjointSpectrumStatement.{0,v} →
  EigenCopiesStatement.{0,v} → EndoscopicSignStatement.{0,v,0,v,0} →
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,v,0}),
    L.IsReductiveModel → CenterSemisimple L → IsPreconnected (kernelImage ψ) → Split ψ →
    EllipticDatum.Bases ψ X.barred → ∀ (U : Values.{0,r} F) (a : Maps U P), Uses U a X.roots →
    Descends X hs T → ∃ R : SiteEmbedded.Realization (Z := Z) X T hs ha U a, R.Factors

end Langlands.Stabilization.StandardModel
