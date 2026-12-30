import Langlands.Stabilization.StandardModel.ParameterDatum
import Langlands.Stabilization.StandardModel.ParameterFibre

/-! # The endoscopic subgroup for the fibre product of L-groups -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data ParameterFibre ParameterDatum DatumSign
universe u v
namespace FibreDatum

variable {W : Type u} [Group W] {K : Type v} (M : K → MatrixLGroup W)

def projection (k : K) : (M k).group →* W :=
  (MonoidHom.snd _ _).comp (M k).group.subtype

abbrev Source := fibre (projection M)

/-- Continuous homomorphic sections of each factor over the same base. -/
def Sections [TopologicalSpace W] : Prop :=
  ∀ k, ∃ b : W →* (M k).group, Continuous b ∧ ∀ w, projection M k (b w) = w

end FibreDatum
open FibreDatum

def FibreDatumStatement : Prop := ConnectedSpace SL₂ ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Type v} (M : K → MatrixLGroup W),
    Sections M → ∀ {L : MatrixLGroup W} (ψ : ParameterImage L (Source M)),
    ψ.projection = base (projection M) → Continuous ψ.matrix →
    IsPreconnected (kernelImage ψ) ∧ Split ψ ∧
    (ParameterDatumStatement.{u,max u v} → Algebraic L.dual → ∀ s : ψ.centralizer,
      Module.End.IsSemisimple (Matrix.toLin' s.val.val) →
      ∃ D : StandardEndoscopicDatum L, D.s = s.val ∧ (SetLike.coe D.group) = extension ψ s ∧
        (∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group) ∧ Adjusted D ψ s)

end Langlands.Stabilization.StandardModel
