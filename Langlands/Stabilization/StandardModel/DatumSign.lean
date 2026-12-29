import Langlands.Stabilization.StandardModel.FixedSign
import Langlands.Stabilization.StandardModel.OuterStabilizer

/-! # Adjoint sign restriction for an embedded standard endoscopic datum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
open scoped Classical
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data ParameterImage EndoscopicSign
universe u v f
namespace DatumSign

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
  {P : Type v} [Group P] (D : StandardEndoscopicDatum L) (ψ : ParameterImage L P)

/-- The same parameter with its codomain restricted to the endoscopic subgroup. -/
def lift (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group) :
    ParameterImage (datumLGroup D) P := ⟨ψ.projection, ψ.matrix, h⟩

/-- The chosen centralizer representative gives the datum up to the dual centre. -/
def Represents (s : ψ.centralizer) : Prop := ∃ z ∈ center L, D.s = z * s.val

end DatumSign

open DatumSign

/-- Existence up to the centre, the fixed Lie algebra comparison, and the resulting
sign identity for every semisimple representative. -/
def DatumSignStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    {P : Type v} [Group P] (D : StandardEndoscopicDatum L) (ψ : ParameterImage L P)
    (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group),
    (∃ s : ψ.centralizer, Represents D ψ s) ∧
    (Algebraic L.dual → ∀ (A : ψ.AdjointBasis) (A' : (lift D ψ h).AdjointBasis)
      (s : ψ.centralizer), Represents D ψ s →
      Nonempty (FixedSign.Embedding A A' s) ∧
      (FixedSignStatement.{u,v,u,f} → TensorTypesStatement.{v} → TensorMultiplicityStatement.{v} →
        AdjointSpectrumStatement.{u,v} → EigenCopiesStatement.{u,v} →
        EndoscopicSignStatement.{u,v,u,v,f} → ∀ (ha : AdjointSignStatement.{u,v,f})
        {F : Type f} [Field F] [NumberField F] (R : RootNumbers A F) (R' : RootNumbers A' F),
        Module.End.IsSemisimple (Matrix.toLin' s.val.val) → FixedSign.Compatible R R' →
        Nonempty (Restriction R R' s) ∧ (ha R').1.exists.choose (lift D ψ h).s =
          (ha R).1.exists.choose (ψ.s * ψ.proj s)))

end Langlands.Stabilization.StandardModel
