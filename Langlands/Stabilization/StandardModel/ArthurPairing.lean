import Langlands.Stabilization.StandardModel.ArthurTensor
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # Self-duality of the plane powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter ArthurPower ArthurTensor

/-- The determinant pairing on two copies of the same plane power. -/
def ArthurPairingStatement : Prop := ArthurPowerStatement → ∀ m : ℕ,
  ∃ b : LinearMap.BilinForm ℂ (Space m), b.IsPerfPair ∧
    (∀ p q r s, b (power m p q) (power m r s) = (p*s - q*r)^m) ∧
    (∀ x y, b y x = (-1 : ℂ)^m * b x y) ∧
    ∀ (g : SL₂) x y, b (act m g x) (act m g y) = b x y

end Langlands.Stabilization.StandardModel
