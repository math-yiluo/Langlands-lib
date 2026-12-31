import Langlands.Stabilization.StandardModel.DatumSign
import Langlands.Stabilization.StandardModel.CommutingPair

/-! # The stabilizer of the embedded standard parameter -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient DatumSign
universe u v
namespace DatumStabilizer

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
  {ψ : ParameterImage L P} (B : Barred ψ.centralizer (fixedG L.untwisted))
  (t : ψ.centralizer) (D : EndoscopicDatum L.untwisted (1 : W → ComplexGL L.untwisted.n))
  (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group)

/-- Project the intersection with the parameter centralizer into the barred group. -/
def image (H : Subgroup (ComplexGL L.n)) : Subgroup (ComplexGL B.m) :=
  (H.subgroupOf ψ.centralizer).map (B.group.subtype.comp B.proj)

/-- The stabilizing lifts already centralize the ambient parameter. -/
def ambient : stabilizingLifts D (lift D ψ h) →* ψ.centralizer :=
  Subgroup.inclusion (fun _ hx => ⟨hx.1.1, hx.2⟩)

/-- The barred centralizer is the quotient of the stabilizing lifts.
The outer map is computed on those same lifts. -/
structure Projection where
  cover : stabilizingLifts D (lift D ψ h) →* CommutingPair.full B.group (B.proj t).val
  value : ∀ a, (cover a).val = (B.proj (ambient D h a)).val
  onto : Function.Surjective cover
  outer : CommutingPair.full B.group (B.proj t).val →* D.Out
  comp : outer.comp cover = outerProjection D (lift D ψ h)
  range : outer.range = outerStabilizer D (lift D ψ h)
  le : image B D.dual ≤ CommutingPair.full B.group (B.proj t).val
  kernel : outer.ker = (image B D.dual).subgroupOf (CommutingPair.full B.group (B.proj t).val)

end DatumStabilizer

/-- Identify the full stabilizer before and after dividing by the fixed centre. -/
def DatumStabilizerStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) (B : Barred ψ.centralizer (fixedG L.untwisted))
    (t : ψ.centralizer) (D : StandardEndoscopicDatum L)
    (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group),
    L.IsReductiveModel → Function.Surjective ψ.projection → D.s = (ψ.distinguished * t).val →
    (∀ x : ψ.centralizer, Commute (B.proj x) (B.proj t) ↔ x.val ∈ D.aut) ∧
    Nonempty (DatumStabilizer.Projection B t D h)

end Langlands.Stabilization.StandardModel
