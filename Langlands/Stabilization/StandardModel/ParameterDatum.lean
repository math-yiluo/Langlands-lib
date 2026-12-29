import Langlands.Stabilization.StandardModel.DatumClass

/-! # The embedded endoscopic subgroup from a centralizer element -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient
universe u v
namespace ParameterDatum

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
  (ψ : ParameterImage L P)

/-- The matrix image of the part of the parameter over the identity. -/
def kernelImage : Set (ComplexGL L.n) :=
  {g | ∃ x, ψ.projection x.1 = 1 ∧ ψ.matrix x = g}

/-- The connected centralizer of the chosen representative in the dual group. -/
def dual (s : ψ.centralizer) : Subgroup (ComplexGL L.n) :=
  neutral (L.dual ⊓ Subgroup.centralizer {s.val})

/-- Arthur's product of the connected centralizer with the parameter image. -/
def extension (s : ψ.centralizer) : Set (ComplexGL L.n × W) :=
  {y | ∃ g ∈ dual ψ s, ∃ x, y = (g * ψ.matrix x, ψ.projection x.1)}

/-- A continuous homomorphic section of the parameter image over the base. -/
def Split [TopologicalSpace W] : Prop := ∃ c : W →* ComplexGL L.n, Continuous c ∧
  ∀ w, ∃ x, ψ.projection x.1 = w ∧ ψ.matrix x = c w

end ParameterDatum

open ParameterDatum DatumSign

def ParameterDatumStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P), Algebraic L.dual → IsPreconnected (kernelImage ψ) → Split ψ →
    ∀ s : ψ.centralizer, Module.End.IsSemisimple (Matrix.toLin' s.val.val) →
      (∃ D : StandardEndoscopicDatum L, D.s = s.val ∧ (SetLike.coe D.group) = extension ψ s ∧
        (∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group) ∧ Adjusted D ψ s) ∧
      (∀ D : StandardEndoscopicDatum L, Represents D ψ s →
        (∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group) → (SetLike.coe D.group) = extension ψ s)

end Langlands.Stabilization.StandardModel
