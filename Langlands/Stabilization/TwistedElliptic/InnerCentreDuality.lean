import Langlands.Stabilization.TwistedElliptic.TamagawaComparison
import Langlands.Stabilization.Elliptic.RegularInnerForm

/-! # The two global dualities on a quasi-split inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic CoefficientConversion

set_option autoImplicit false

/-- The degree-one adelic-class group and localization kernel of a connected
reductive group, in the dual-centre coordinates of its quasi-split inner form. -/
def InnerCentreDualityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G Q : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G),
    IsQuasiSplit Q → ∀ (e : overClosure G ≅ overClosure Q),
    (∀ σ : Gal(AlgebraicClosure F/F), ∃ u : Geom Q, ∀ x : Geom G,
      geomIso e (σ • x) = u * (σ • geomIso e x) * u⁻¹) →
    ∀ a : Choice F Q, CentreDuality hG (centreAction a) (centreAction_open a)

namespace InnerCentreDualityStatement

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} (h : InnerCentreDualityStatement)

include h

theorem ambient (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G) (a : Choice F L.group) :
    CentreDuality hG (centreAction a) (centreAction_open a) :=
  h hG L.quasiSplit D.groupIso (fun σ => ⟨D.u σ, D.group_descent σ⟩) a

theorem quasiSplit (hG : IsQuasiSplit G) (a : Choice F G) :
    CentreDuality hG.isConnectedReductive (centreAction a) (centreAction_open a) := by
  refine h hG.isConnectedReductive hG (Iso.refl _) (fun σ => ⟨1, fun x => ?_⟩) a
  have he (g : Geom G) : geomIso (Iso.refl (overClosure G)) g = g := by
    rw [geomIso, MulEquiv.trans_apply, MulEquiv.trans_apply, rationalPoints.mapEquiv_apply]
    have hid (z : rationalPoints (overClosure G)) : rationalPoints.map (𝟙 (overClosure G)) z = z := by
      exact Category.comp_id z
    rw [Iso.refl_hom, hid, MulEquiv.apply_symm_apply]
  rw [he, he, one_mul, inv_one, mul_one]

end InnerCentreDualityStatement

end Langlands.Stabilization.TwistedElliptic
