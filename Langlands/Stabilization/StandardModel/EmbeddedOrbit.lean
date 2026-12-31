import Langlands.Stabilization.StandardModel.DatumStabilizer
import Langlands.Stabilization.StandardModel.OrbitDatum

/-! # The orbit diagram of an embedded standard datum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient DatumSign DatumStabilizer
universe u v
namespace EmbeddedOrbit

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
  {ψ : ParameterImage L P} (B : Barred ψ.centralizer (fixedG L.untwisted))
  (t : ψ.centralizer) (D : EndoscopicDatum L.untwisted (1 : W → ComplexGL L.untwisted.n))
  (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group)

/-- Realize the diagram with the projected endoscopic centralizer and fixed centre. -/
structure Realization where
  projection : Projection B t D h
  finite : Fintype D.Out
  connected : neutral (CommutingPair.full B.group (B.proj t).val) ≤ image B D.dual
  reductive : Reductive (image B D.dual)
  quotient : Barred (image B D.dual) (image B (fixedH D))
  finiteCentre : Finite quotient.proj.ker

/-- Use the actual outer projection, fixed centre and quotient at the barred element. -/
def toOrbitDatum (R : Realization B t D h) : OrbitDatum.{0} B.group (B.proj t).val where
  J := image B D.dual
  le := R.projection.le
  connected := R.connected
  Out := D.Out
  finite := R.finite
  map := R.projection.outer
  kernel := R.projection.kernel
  Z := image B (fixedH D)
  Q := R.quotient
  finiteCentre := R.finiteCentre

end EmbeddedOrbit

/-- The full orbit diagram exists at every translated elliptic representative. -/
def EmbeddedOrbitStatement : Prop :=
  DatumStabilizerStatement.{u,v} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) (B : Barred ψ.centralizer (fixedG L.untwisted))
    (t : ψ.centralizer) (D : StandardEndoscopicDatum L)
    (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group),
    L.IsReductiveModel → Function.Surjective ψ.projection → D.s = (ψ.distinguished * t).val →
    Elliptic B.group (B.proj t).val → Nonempty (EmbeddedOrbit.Realization B t D h)

end Langlands.Stabilization.StandardModel
