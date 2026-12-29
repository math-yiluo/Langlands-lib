import Langlands.Stabilization.StandardModel.DatumClass
import Langlands.Stabilization.StandardModel.LocalSignRestriction

/-! # The endoscopic sign for an embedded global dual model -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
open _root_.AlgebraicGeometry
namespace Langlands.Stabilization.StandardModel
open GroupScheme Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data ParameterImage
  LocalSign DatumSign Elliptic
universe u v r

/-- Sign comparison on the global dual model after pullback to the Weil source.
The endoscopic local values are obtained from the same prescription, with
conjugate local maps permitted. -/
def GlobalDatumSignStatement : Prop := DatumClassStatement.{u,v} → DatumSignStatement.{u,v,0} →
  LocalSignRestrictionStatement.{u,v,u,0,r} → FixedSignStatement.{u,v,u,0} →
  TensorTypesStatement.{v} → TensorMultiplicityStatement.{v} → AdjointSpectrumStatement.{u,v} →
  EigenCopiesStatement.{u,v} → EndoscopicSignStatement.{u,v,u,v,0} →
  ∀ (ha : AdjointSignStatement.{u,v,0}) {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive G →
    ∀ {M : MatrixLGroup Gal(AlgebraicClosure F/F)}, DualModel F G M →
    ∀ {W : Type u} [Group W] [TopologicalSpace W] (π : W →* Gal(AlgebraicClosure F/F))
      {P : Type v} [Group P] (D : StandardEndoscopicDatum (M.weilPullback π))
      (ψ : ParameterImage (M.weilPullback π) P) (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group)
      (A : ψ.AdjointBasis) (A' : (lift D ψ h).AdjointBasis) (U : Values.{0,r} F) (a b : Maps U P),
      Conjugate b a → ∀ R : RootNumbers A F, Uses U a R →
      (∃! x, HasClass D ψ x) ∧ (∃ R' : RootNumbers A' F, Uses U b R') ∧
      ∀ R' : RootNumbers A' F, Uses U b R' →
        (∀ s : ψ.centralizer, Represents D ψ s →
          (ha R').1.exists.choose (lift D ψ h).s = (ha R).1.exists.choose (ψ.s * ψ.proj s)) ∧
        (∀ x, HasClass D ψ x →
          (ha R').1.exists.choose (lift D ψ h).s = (ha R).1.exists.choose (ψ.s * x))

end Langlands.Stabilization.StandardModel
