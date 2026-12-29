import Langlands.Stabilization.StandardModel.DatumSign
import Langlands.Endoscopy.Rigid.Global.CentralAdjustment

/-! # The component of an embedded standard datum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data Endoscopy.Rigid.Global
universe u v
namespace DatumSign

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
  {P : Type v} [Group P] (D : StandardEndoscopicDatum L) (ψ : ParameterImage L P)

/-- A representative adjusted to centralize the entire endoscopic extension. -/
def Adjusted (s : ψ.centralizer) : Prop := Represents D ψ s ∧
  ∀ x : ComplexGL L.n × W, x ∈ D.group → Commute s.val x.1

/-- The component obtained by projection after central adjustment. -/
def HasClass (x : ψ.Components) : Prop := ∃ s : ψ.centralizer, Adjusted D ψ s ∧ ψ.proj s = x

end DatumSign

open DatumSign

def DatumClassStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    {P : Type v} [Group P] (D : StandardEndoscopicDatum L) (ψ : ParameterImage L P),
    (∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group) →
    (∃! x, HasClass D ψ x) ∧
    ∀ s : ψ.centralizer, Represents D ψ s →
      (Function.Surjective ψ.projection → Adjusted D ψ s) ∧
      (CenterSemisimple L → Module.End.IsSemisimple (Matrix.toLin' s.val.val))

end Langlands.Stabilization.StandardModel
