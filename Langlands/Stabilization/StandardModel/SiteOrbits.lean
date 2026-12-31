import Langlands.Stabilization.StandardModel.OrbitDatum
import Langlands.Stabilization.StandardModel.EllipticDatum
import Langlands.Stabilization.StandardModel.SiteRegroup

/-! # Orbits and the component forms at an ordinary site -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.StandardModel
open Langlands.Global Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Endoscopy.Rigid.Global
  Global Global.HeckeData Coefficient ParameterImage ParameterDatum LocalSign
  EllipticClasses EndoscopicRegrouping FibreComparison
universe v i j r l
namespace SiteOrbits
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,v,0})
    {Y : Type i} (s : Y → X.barred.group) (D : ∀ y, OrbitDatum.{j} X.barred.group (s y).val)

/-- Read the component before translation on a representative of the full class. -/
def label (y : Y) : ψ.Components :=
  (ψ.barredEquiv X.barred).symm (OrbitCount.projection X.barred.group (s y))

/-- Identify the given connected lists with the cosets, keeping the full
representatives and the group diagram for each of them. -/
structure Matching where
  indices : ∀ y, (D y).Indices (s := s y) (ψ.barredEquiv X.barred)
  e : EndoscopicRegrouping.Classes T.reps
    (fun y => (D y).orbit (ψ.barredEquiv X.barred) (indices y))
  representative : ∀ y c, let t := e ⟨y,c⟩
    t.1 = label X s y ∧ ∃ b : X.barred.group,
      coset (ψ.barredEquiv X.barred) (s y) b = c ∧ b.val * (s y).val * b.val⁻¹ = t.2.val
  compare : ∀ y c, let t := e ⟨y,c⟩
    QuotientAt ((D y).orbit (ψ.barredEquiv X.barred) (indices y))
      (cent X.barred.group ((X.barred.proj ψ.distinguished).val * t.2.val)) ∧
    FibreSigns.Datum.{0,v,r} (Z := Z) X ha t.2.val
      (((ha X.roots).1.exists.choose (label X s y) : ℤ) : ℂ) ∧
    ∀ f, X.endo hs (ψ.s * label X s y) f = T.endo t.1 t.2.val f

/-- The input to regrouping, with the prescribed lifts and the same full
representatives, diagram, component signs and linear forms. -/
def toOrbits [Fintype Y] (M : Matching.{v,i,j,r} (Z := Z) X T hs ha s D)
    {O : Type} [Group O] (H : Subgroup O) {A : Type l} [Fintype A] (e : A ≃ (O ⧸ H)) :
    SiteRegroup.Orbits.{v,l,i,j,r} (Z := Z) X T hs ha H where
  lifts := A
  classes := e
  Y := Y
  B := fun y => (D y).orbit (ψ.barredEquiv X.barred) (M.indices y)
  e := M.e
  ε := fun y => (((ha X.roots).1.exists.choose (label X s y) : ℤ) : ℂ)
  value := fun f y => X.endo hs (ψ.s * label X s y) f
  compare := M.compare

end SiteOrbits

/-- Supply the endoscopic orbit comparison simultaneously for all tests. -/
def SiteOrbitsStatement : Prop :=
  ParameterImageStatement.{0,v,0} → ParameterDatumStatement.{0,v} → DatumSignStatement.{0,v,0} →
  LocalSignRestrictionStatement.{0,v,0,0,r} → FixedSignStatement.{0,v,0,0} →
  TensorTypesStatement.{v} → TensorMultiplicityStatement.{v} → AdjointSpectrumStatement.{0,v} →
  EigenCopiesStatement.{0,v} → EndoscopicSignStatement.{0,v,0,v,0} →
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (T : Fibres X) (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,v,0}),
    Algebraic L.dual → CenterSemisimple L → IsPreconnected (kernelImage ψ) → Split ψ →
    EllipticDatum.Bases ψ X.barred → ∀ (U : Values.{0,r} F) (a : Maps U P), Uses U a X.roots →
    Descends X hs T → ∀ {Y : Type i} (s : Y → X.barred.group), FullReps X.barred.group s →
    ∀ D : ∀ y, OrbitDatum.{j} X.barred.group (s y).val,
    Nonempty (SiteOrbits.Matching.{v,i,j,r} (Z := Z) X T hs ha s D)

end Langlands.Stabilization.StandardModel
