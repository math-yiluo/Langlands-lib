import Langlands.Stabilization.StandardModel.EmbeddedOrbit
import Langlands.Stabilization.StandardModel.EmbeddedQuotient
import Langlands.Stabilization.StandardModel.ParameterDatum

/-! # Embedded standard data representing full elliptic classes -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient DatumSign ParameterDatum
  EllipticClasses
universe u v
namespace EmbeddedClasses

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
  {ψ : ParameterImage L P} (B : Barred ψ.centralizer (fixedG L.untwisted))

/-- The datum, parameter and both projections at a translated representative. -/
structure Entry (t : ψ.centralizer) where
  D : EndoscopicDatum L.untwisted (1 : W → ComplexGL L.untwisted.n)
  element : D.s = (ψ.distinguished * t).val
  subgroup : (SetLike.coe D.group) = extension ψ (ψ.distinguished * t)
  lands : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group
  adjusted : Adjusted D ψ (ψ.distinguished * t)
  elliptic : D.IsElliptic
  diagram : EmbeddedOrbit.Realization B t D lands
  comparison : EmbeddedQuotient.Comparison B D lands diagram.quotient
  automorphisms : barredAutOrder D = Nat.card D.Out

/-- A finite list of lifts before translation, with embedded data after translation. -/
structure Family where
  Y : Type
  [finite : Fintype Y]
  t : Y → ψ.centralizer
  reps : FullReps B.group (fun y => B.proj (t y))
  entry : ∀ y, Entry B (t y)

attribute [instance] Family.finite

variable {B}

/-- The diagram at the chosen lift with the actual datum outer group. -/
def Family.orbitDatum (A : Family B) (y : A.Y) : OrbitDatum.{0} B.group (B.proj (A.t y)).val :=
  EmbeddedOrbit.toOrbitDatum B _ _ _ (A.entry y).diagram

end EmbeddedClasses

/-- Realize the full elliptic classes with embedded standard elliptic data and lifted parameters. -/
def EmbeddedClassesStatement : Prop :=
  EllipticClassesStatement.{0} → ParameterDatumStatement.{u,v} → DatumStabilizerStatement.{u,v} →
  EmbeddedOrbitStatement.{u,v} → EmbeddedQuotientStatement.{u,v} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) (B : Barred ψ.centralizer (fixedG L.untwisted))
    (R : ψ.Components → Finset (ComplexGL B.m)),
    (∀ x, EllReps B.group (B.component (ψ.barredEquiv B x)) (R x)) →
    L.IsReductiveModel → IsPreconnected (kernelImage ψ) → Split ψ →
    (∀ t : ψ.centralizer, Elliptic B.group (B.proj t).val →
      Module.End.IsSemisimple (Matrix.toLin' (ψ.distinguished * t).val.val)) →
    Nonempty (EmbeddedClasses.Family B)

end Langlands.Stabilization.StandardModel
