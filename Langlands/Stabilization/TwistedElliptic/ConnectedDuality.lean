import Langlands.Stabilization.TwistedElliptic.InnerCocenterOrder
import Langlands.Stabilization.TwistedElliptic.InnerAction
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaProof
import Langlands.Stabilization.TwistedElliptic.ShaOrder

/-! # Dual-centre coordinates on an arbitrary inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic TorusClass Coefficient CoefficientConversion
  Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
  (e : overClosure G ≅ overClosure H)
  (he : ∀ σ : Gal(AlgebraicClosure F/F), ∃ u : Geom H, ∀ x : Geom G,
    geomIso e (σ • x) = u * (σ • geomIso e x) * u⁻¹)

include hG hH he in
/-- Pointwise inner descent gives conjugacy of the scheme morphisms. -/
theorem isInnerGeometric_of_descent : Singular.IsInnerGeometric (AlgebraicClosure F) e := by
  choose u hu using he
  intro σ
  let n := ((geomEquiv H).symm (u σ))⁻¹
  refine ⟨n, (descentConjugate_eq_comp_innerIso σ hG hH e n ?_).symm⟩
  exact fun x => conj_inv_of_eq (PinnedTwist.group_descent_on_points e u hu σ x)

variable [NumberField F]

/-- The Tate–Nakayama comparison for the ambient row of any resolution,
using fundamental group coordinates on an inner form. -/
def TorusResolution.ambientTateOfDescent {I : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (e : overClosure G ≅ overClosure H)
    (he : ∀ σ : Gal(AlgebraicClosure F/F), ∃ u : Geom H, ∀ x : Geom G,
      geomIso e (σ • x) = u * (σ • geomIso e x) * u⁻¹) (a : Choice F H) :
    R.AmbientClassH1 ≃* Multiplicative (TorsionCoinvariants (centreAction a)) :=
  R.ambientTate a e (isInnerGeometric_of_descent hG hH e he)

include hH he in
/-- Both degree-one comparisons hold in the coordinates of every connected
reductive inner form, including a non-quasi-split one. -/
theorem centreDuality_of_innerDescent (a : Choice F H) :
    CentreDuality hG (centreAction a) (centreAction_open a) :=
  (centreDuality_iff_shaOrder hG a e (isInnerGeometric_of_descent hG hH e he)
    connectedTamagawa).mpr (shaOrder_of_connectedReductive hG)

end Langlands.Stabilization.TwistedElliptic
