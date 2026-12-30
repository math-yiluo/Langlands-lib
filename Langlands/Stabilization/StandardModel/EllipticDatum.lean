import Langlands.Stabilization.StandardModel.ParameterDatum
import Langlands.Stabilization.StandardModel.FibreSigns

/-! # Endoscopic parameters and signs at elliptic representatives -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.StandardModel
open Langlands.Global Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Endoscopy.Rigid.Global
  Global Global.HeckeData Coefficient ParameterImage ParameterDatum DatumSign LocalSign
universe u v r
namespace EllipticDatum

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
  (ψ : ParameterImage L P) (B : Barred ψ.centralizer (fixedG L.untwisted))

/-- Adjoint bases only on the embedded subgroups for the translated elliptic elements. -/
def Bases : Prop :=
  ∀ t : ψ.centralizer, Elliptic B.group (B.proj t).val →
    ∀ D : StandardEndoscopicDatum L, D.s = (ψ.distinguished * t).val →
    (SetLike.coe D.group) = extension ψ (ψ.distinguished * t) →
    ∀ h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group,
      Nonempty (lift D ψ h).AdjointBasis

end EllipticDatum

/-- Obtain the translated datum and its sign from a common local prescription. -/
def EllipticDatumStatement : Prop :=
  ParameterImageStatement.{u,v,0} → ParameterDatumStatement.{u,v} → DatumSignStatement.{u,v,0} →
  LocalSignRestrictionStatement.{u,v,u,0,r} → FixedSignStatement.{u,v,u,0} →
  TensorTypesStatement.{v} → TensorMultiplicityStatement.{v} → AdjointSpectrumStatement.{u,v} →
  EigenCopiesStatement.{u,v} → EndoscopicSignStatement.{u,v,u,v,0} →
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} (X : ComponentForms ψ Z.D σ p)
    (ha : AdjointSignStatement.{u,v,0}),
    Algebraic L.dual → CenterSemisimple L → IsPreconnected (kernelImage ψ) → Split ψ →
    EllipticDatum.Bases ψ X.barred → ∀ (U : Values.{0,r} F) (a : Maps U P), Uses U a X.roots →
    (∀ t : ψ.centralizer, Elliptic X.barred.group (X.barred.proj t).val →
      Module.End.IsSemisimple (Matrix.toLin' (ψ.distinguished * t).val.val)) ∧
    ∀ (x : ψ.Components) (s : ComplexGL X.barred.m),
      s ∈ X.barred.component (ψ.barredEquiv X.barred x) → Elliptic X.barred.group s →
      FibreSigns.Datum.{u,v,r} (Z := Z) X ha s (((ha X.roots).1.exists.choose x : ℤ) : ℂ)

end Langlands.Stabilization.StandardModel
