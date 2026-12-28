import Langlands.Stabilization.TwistedElliptic.AmbientTate
import Langlands.Stabilization.Singular.CentreTransportProof
import Langlands.Stabilization.Singular.DualCentre
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # The localization order in the coordinates of an inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic Coefficient CoefficientConversion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- Comparison of the localization orders for a group and its dual centre,
with no reference to any marked torus or inner form. -/
def HasShaOrder {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) : Prop :=
  Nat.card (ShaOne G) = Nat.card (Singular.DualCentreSha hG)

variable (hG : IsConnectedReductive G) (a : Choice F H) (φ : overClosure G ≅ overClosure H)
  (hφ : Singular.IsInnerGeometric (AlgebraicClosure F) φ)

/-- Pull the localization kernel back to the centre in the original coordinates. -/
def innerCentreSha :
    CentreSha a ≃+ Singular.DualCentreSha hG := by
  let c := chosenChoice F G hG
  have ht := (Singular.innerFundamental F (AlgebraicClosure F) G H c a φ hφ).2.exists
  let L : (centreAction c).Equiv (centreAction a) :=
    Representation.Equiv.mk ht.choose (fun σ => LinearMap.ext (ht.choose_spec.2 σ))
  exact (Singular.centreTransport F _ _ (centreAction c) (centreAction a)
    (centreAction_open c) (centreAction_open a) L).2.1.choose_spec.choose

include hφ in
theorem centreDuality_iff_shaOrder (ht : ConnectedTamagawaStatement.{0}) :
    CentreDuality hG (centreAction a) (centreAction_open a) ↔ HasShaOrder hG := by
  let e := innerCentreSha hG a φ hφ
  have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  constructor
  · exact fun h => h.kernel_card.trans (Nat.card_congr e.toEquiv)
  intro h
  apply centreDuality_of_sha ht hG a φ hφ
  let _ := (ht hG).1
  let _ := (kerOneFacts (centreAction a) (centreAction_open a)).1
  obtain ⟨u⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Multiplicative (CentreSha a)) ℂ
  have hc : Nat.card (ShaOne G) = Nat.card (Multiplicative (CentreSha a)) :=
    Eq.trans h (Nat.card_congr e.symm.toEquiv)
  obtain ⟨v⟩ := Finite.card_eq.mp hc
  exact ⟨v.trans u.symm.toEquiv⟩

end Langlands.Stabilization.TwistedElliptic
