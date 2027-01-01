import Langlands.Theta.FourierWeil.FiniteGraph
import Langlands.Theta.WeilIndex.WittRoots
import Langlands.GroupTheory.CentralCocyclePushout

/-! # Descent to the eighth-root pushout -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss Langlands.GroupTheory
open Langlands.LinearMap.BilinForm (isometryGroup)
open NormalizedTwoCocycle.Extension (projection)
open CentralTwoCocycle (toCenter)
attribute [local instance] Langlands.trivialCoefficientAction

universe u v w

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {L M : Submodule k V} {ψ : AddChar k ℂ}
  {A : Type v} [CommGroup A]

section Pushout

variable {B : Type w} [CommGroup B] (σ : CentralTwoCocycle (isometryGroup η) A) (θ : A →* B)

/-- The semidirect product formed with the central pushout of a cocycle extension. -/
abbrev PushoutJacobi := Jacobi
  (centralPushoutProjection σ.groupExtension σ.groupExtension_central (toCenter θ))

/-- Passage from the original semidirect product to the central pushout model. -/
def jacobiToPushout : Jacobi (projection σ) →* PushoutJacobi σ θ :=
  SemidirectProduct.map (MonoidHom.id _) (centralPushoutFromOld σ.groupExtension
    σ.groupExtension_central (toCenter θ)) (by
      intro x
      rw [← σ.mapEquivPushout_changeCoefficients θ x]
      apply MonoidHom.ext
      intro y
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
        CentralTwoCocycle.projection_mapEquivPushout, CentralTwoCocycle.changeCoefficients_right,
        NormalizedTwoCocycle.Extension.projection_apply])

/-- Identify the pushout with the model given by the cocycle `θ ∘ σ`. -/
def pushoutCoordinates : PushoutJacobi σ θ ≃* Jacobi (projection (σ.map θ)) :=
  (SemidirectProduct.congr (φ₁ := (isometryAction η).comp (projection (σ.map θ)))
    (φ₂ := (isometryAction η).comp (centralPushoutProjection σ.groupExtension
      σ.groupExtension_central (toCenter θ))) (MulEquiv.refl _) (σ.mapEquivPushout θ) (by
        intro x
        simp only [MonoidHom.comp_apply, CentralTwoCocycle.projection_mapEquivPushout,
          NormalizedTwoCocycle.Extension.projection_apply]
        rfl)).symm

@[simp] theorem pushoutCoordinates_left (x : PushoutJacobi σ θ) :
    (pushoutCoordinates σ θ x).left = x.left := rfl

@[simp] theorem pushoutCoordinates_old (x : Jacobi (projection σ)) :
    (pushoutCoordinates σ θ (jacobiToPushout σ θ x)).right = σ.changeCoefficients θ x.right := by
  change (σ.mapEquivPushout θ).symm (centralPushoutFromOld σ.groupExtension
    σ.groupExtension_central (toCenter θ) x.right) = _
  rw [← σ.mapEquivPushout_changeCoefficients θ, MulEquiv.symm_apply_apply]

/-- Inclusion of the new coefficient group, with trivial Heisenberg component. -/
def pushoutCenter : B →* PushoutJacobi σ θ :=
  SemidirectProduct.inr.comp (centralPushoutInl σ.groupExtension σ.groupExtension_central (toCenter θ))

@[simp] theorem pushoutCoordinates_center (b : B) :
    pushoutCoordinates σ θ (pushoutCenter σ θ b) =
      SemidirectProduct.inr (NormalizedTwoCocycle.Extension.inl (σ.map θ) b) := by
  apply SemidirectProduct.ext
  · rfl
  · change (σ.mapEquivPushout θ).symm (centralPushoutInl σ.groupExtension
      σ.groupExtension_central (toCenter θ) b) = _
    rw [← σ.mapEquivPushout_inl θ, MulEquiv.symm_apply_apply]
    rfl

end Pushout

variable [Finite k] [Finite V] (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate)
  (hψ : ψ ≠ 1) (hL : IsLagrangian η L) (hM : IsLagrangian η M)
  (χ : Multiplicative (QW k) →* A) (θ : A →* rootsOfUnity 8 ℂ)
  (fact : θ.comp χ = gammaTildeEight hψ)

/-- The included character of the coefficients recovers the circle-valued scalar. -/
theorem factor_circle (fact : θ.comp χ = gammaTildeEight hψ) :
    ((rootsOfUnitytoCircle 8).comp θ).comp χ = gammaTilde hψ := by
  rw [MonoidHom.comp_assoc, fact, gammaTildeEight_circle]

/-- Action on the central pushout along a factor of the eighth-root character. -/
def pushoutFourierWeil : Representation ℂ
    (PushoutJacobi ((graphCocycle hτ ha hn).map χ) θ)
    (lagrangianEquivariantSubmodule η ψ L) :=
  (graphFourierWeil hτ ha hn hψ hL (θ.comp χ) (rootsOfUnitytoCircle 8)
    (factor_circle hψ χ θ fact)).comp
      (pushoutCoordinates ((graphCocycle hτ ha hn).map χ) θ).toMonoidHom

theorem pushoutFourierWeil_old (x : Jacobi (projection ((graphCocycle hτ ha hn).map χ))) :
    pushoutFourierWeil hτ ha hn hψ hL χ θ fact
      (jacobiToPushout ((graphCocycle hτ ha hn).map χ) θ x) =
    graphFourierWeil hτ ha hn hψ hL χ ((rootsOfUnitytoCircle 8).comp θ)
      (factor_circle hψ χ θ fact) x := by
  apply LinearMap.ext
  intro f
  refine (graphFourierWeil_apply hτ ha hn hψ hL (θ.comp χ) (rootsOfUnitytoCircle 8)
    (factor_circle hψ χ θ fact) (pushoutCoordinates ((graphCocycle hτ ha hn).map χ) θ
      (jacobiToPushout ((graphCocycle hτ ha hn).map χ) θ x)) f).trans ?_
  refine Eq.trans ?_ (graphFourierWeil_apply hτ ha hn hψ hL χ ((rootsOfUnitytoCircle 8).comp θ)
    (factor_circle hψ χ θ fact) x f).symm
  erw [pushoutCoordinates_old, CentralTwoCocycle.changeCoefficients_left,
    CentralTwoCocycle.changeCoefficients_right]
  rfl

theorem pushoutFourierWeil_central (z : rootsOfUnity 8 ℂ)
    (f : lagrangianEquivariantSubmodule η ψ L) :
    pushoutFourierWeil hτ ha hn hψ hL χ θ fact
      (pushoutCenter ((graphCocycle hτ ha hn).map χ) θ z) f = (z.val : ℂ) • f := by
  erw [pushoutFourierWeil, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    pushoutCoordinates_center]
  exact graphFourierWeil_central hτ ha hn hψ hL (θ.comp χ) (rootsOfUnitytoCircle 8)
    (factor_circle hψ χ θ fact) z f

theorem pushoutFourierWeil_unitary (x : PushoutJacobi ((graphCocycle hτ ha hn).map χ) θ)
    (f f' : lagrangianEquivariantSubmodule η ψ L) :
    modelPair (pushoutFourierWeil hτ ha hn hψ hL χ θ fact x f)
      (pushoutFourierWeil hτ ha hn hψ hL χ θ fact x f') = modelPair f f' :=
  graphFourierWeil_unitary hτ ha hn hψ hL (θ.comp χ) (rootsOfUnitytoCircle 8)
    (factor_circle hψ χ θ fact) (pushoutCoordinates ((graphCocycle hτ ha hn).map χ) θ x) f f'

/-- The Fourier change of polarization remains an equivalence on the pushout. -/
def pushoutFourierWeilEquiv :
    Representation.Equiv (pushoutFourierWeil hτ ha hn hψ hL χ θ fact)
      (pushoutFourierWeil hτ ha hn hψ hM χ θ fact) :=
  Representation.Equiv.mk (fourierEquiv ha hψ hL hM) fun x => LinearMap.ext
    (fourier_graphFourierWeil hτ ha hn hψ hL hM (θ.comp χ) (rootsOfUnitytoCircle 8)
      (factor_circle hψ χ θ fact) (pushoutCoordinates ((graphCocycle hτ ha hn).map χ) θ x))

/-- Restriction to the pushout group in Definition A.8.7. -/
def pushoutWeil : Representation ℂ
    (CentralPushout ((graphCocycle hτ ha hn).map χ).groupExtension
      ((graphCocycle hτ ha hn).map χ).groupExtension_central (toCenter θ))
    (lagrangianEquivariantSubmodule η ψ L) :=
  (pushoutFourierWeil hτ ha hn hψ hL χ θ fact).comp SemidirectProduct.inr

/-- The genuine semidirect product representation from full Witt coefficients. -/
abbrev finiteFourierWeil :=
  pushoutFourierWeil hτ ha hn hψ hL (MonoidHom.id _) (gammaTildeEight hψ) rfl

/-- Its Fourier–Weil restriction to the eighth-root extension. -/
abbrev finiteWeil := pushoutWeil hτ ha hn hψ hL (MonoidHom.id _) (gammaTildeEight hψ) rfl

end Langlands.Theta.FourierWeil
