import Langlands.Stabilization.StandardModel.DatumTransport
import Langlands.Stabilization.Global.HeckeKernels
import Langlands.Stabilization.Global.HeckePrincipal

/-! # The ordinary coefficient at a matched endoscopic occurrence -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Endoscopy.Global
  Coefficient Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeCentre
namespace SiteWeight
variable {F : Type} [Field F] [NumberField F] {S : Setting F} {c : S.Eell}

/-- Centre actions on the chosen global representative split into cyclic pieces. -/
def Cyclic (E : S.RealizedRepresentative c) : Prop :=
  let A := E.realization.globalData E.property.2 E.centreG E.centreH
  CyclicPieces A.G.ρ ∧ CyclicPieces A.H.ρ

/-- Identify an embedded datum with the representative at an ordinary Hecke class
for the purpose of comparing the centre and automorphism indices. -/
def Matched {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    {a : W → ComplexGL L.untwisted.n} (D : EndoscopicDatum L.untwisted a)
    (E : S.RealizedRepresentative c) : Prop :=
  ∃ e : L.untwisted.dual ≃* S.L.untwisted.dual, DatumTransport.Compatible D E.datum.datum e

end SiteWeight

/-- Read the factor for an embedded occurrence off the ordinary class coefficient. -/
def SiteWeightStatement : Prop :=
  DatumTransportStatement.{0,0} → HeckeKernelsStatement.{0} → KerOneStatement →
  ∀ {F : Type} [Field F] [NumberField F] {S : Setting F} {c : S.Eell}
    (E : S.RealizedRepresentative c), SiteWeight.Cyclic E →
    let A := E.realization.globalData E.property.2 E.centreG E.centreH
    k A = 1 ∧ ∀ {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
      {a : W → ComplexGL L.untwisted.n} (D : EndoscopicDatum L.untwisted a),
      SiteWeight.Matched D E → (S.iota c : ℂ) =
        (barredCentreOrder D : ℂ)⁻¹ * (Nat.card D.Out : ℂ)⁻¹

end Langlands.Stabilization.StandardModel
