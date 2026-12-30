import Langlands.Stabilization.TwistedElliptic.HasseOrder
import Langlands.Stabilization.Descent.CentreLocalizationProof
import Langlands.Endoscopy.LocalDuality.ZExtensionClassesProof

/-! # Invariance of the dual localization kernel under a z-extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Elliptic Coefficient Singular
open Langlands.Geometry.Building.Kottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- A surjection on fundamental groups with permutation kernel induces an
isomorphism on the first localization kernels of the complex dual centres. -/
theorem dualCentreShaMap_bijective_of_permutation (hH : IsConnectedReductive H)
    (hG : IsConnectedReductive G) (p : H ⟶ G)
    (hs : Function.Surjective (fundamentalGroupMap F K H G hH hG p))
    {I : Type} [Finite I] (b : Module.Basis I ℤ (LinearMap.ker (fundamentalGroupMap F K H G hH hG p)))
    (hb : ∀ σ i, ∃ j, fundamentalGroupGalois F H K hH σ (b i) = (b j : fundamentalGroup F H K hH)) :
    Function.Bijective (dualCentreShaMap hH hG p) := by
  let a := chosenChoice F H hH
  let c := chosenChoice F G hG
  obtain ⟨e, he⟩ := Descent.centreLocalization (centreAction a) (centreAction c)
    (centreAction_open a) (centreAction_open c) (fundamentalGroupMap F K H G hH hG p)
    (algebraicFundamentalGroupMap F K H G hH hG a c p).2.2.1 hs b hb
  have h : ⇑(dualCentreShaMap hH hG p) = ⇑e := by
    funext x
    exact Subtype.ext (he x).symm
  rw [h]
  exact e.bijective

variable (z : ZExtension G)

local notation "hH" => z.isZExtension.source_reductive
local notation "hG" => z.isZExtension.target_reductive
local notation "hZ" => z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting

/-- The projection of a z-extension has permutation kernel on the algebraic
fundamental groups, coming from the induced central torus. -/
theorem dualCentreShaMap_bijective_zExtension :
    Function.Bijective (dualCentreShaMap hH hG z.p) := by
  obtain ⟨hi, hp, he⟩ := centralTorusFundamentalExactness.zExtension F K z
  obtain ⟨I, b, hb⟩ := IsInducedTorus.exists_permuted_fundamentalGroup_basis F K z.Z
    z.isZExtension.induced
  have : Module.Finite ℤ (fundamentalGroup F z.Z.toGrp K hZ) :=
    (chosenChoice F z.Z.toGrp hZ).atChoice_finite K
  have : Finite I := Module.Finite.finite_basis b
  let i := fundamentalGroupMap F K z.Z.toGrp z.H hZ hH z.i
  let e := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he)
  apply dualCentreShaMap_bijective_of_permutation hH hG z.p hp (b.map e)
  intro σ j
  obtain ⟨k, hk⟩ := hb σ j
  refine ⟨k, ?_⟩
  change fundamentalGroupGalois F z.H K hH σ (i (b j)) = i (b k)
  rw [← hk]
  exact ((algebraicFundamentalGroupMap F K z.Z.toGrp z.H hZ hH
    (chosenChoice F z.Z.toGrp hZ) (chosenChoice F z.H hH) z.i).2.2.1 σ (b j)).symm

/-- Restriction along the projection, as an additive equivalence. -/
def zExtensionCentreEquiv : DualCentreSha hG ≃+ DualCentreSha hH :=
  AddEquiv.ofBijective _ (dualCentreShaMap_bijective_zExtension z)

theorem zExtensionCentreEquiv_apply (x : DualCentreSha hG) :
    zExtensionCentreEquiv z x = dualCentreShaMap hH hG z.p x := rfl

theorem card_dualCentreSha_zExtension :
    Nat.card (DualCentreSha hG) = Nat.card (DualCentreSha hH) :=
  Nat.card_congr (zExtensionCentreEquiv z).toEquiv

end Langlands.Stabilization.TwistedElliptic
