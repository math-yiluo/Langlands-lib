import Langlands.Stabilization.StandardModel.ArthurPairing
import Mathlib.LinearAlgebra.Contraction

/-! # Duality of three-factor summands of the adjoint action -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter ArthurPower ArthurTensor
namespace TriplePairing

variable {L R L' R' : Type}
  [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R]
  [AddCommGroup L'] [Module ℂ L'] [AddCommGroup R'] [Module ℂ R']

abbrev Pair (L R : Type) [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R] :=
  L →ₗ[ℂ] R →ₗ[ℂ] ℂ

abbrev Block (L R : Type) [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R] (m : ℕ) :=
  L ⊗[ℂ] (R ⊗[ℂ] Space m)

def Preserves (p : Pair L R) (A : Module.End ℂ L) (B : Module.End ℂ R) : Prop :=
  ∀ x y, p (A x) (B y) = p x y

def move (A : Module.End ℂ L) (B : Module.End ℂ R) (m : ℕ) (g : SL₂) :
    Module.End ℂ (Block L R m) := TensorProduct.map A (TensorProduct.map B (act m g))

/-- Simultaneous pullback identity and values on pure tensors. -/
def Product (m : ℕ) (a : Pair L L') (b : Pair R R')
    (c : Pair (Block L R m) (Block L' R' m)) : Prop :=
  c.IsPerfPair ∧
  (∀ x x' y y' p q r s,
    c (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] power m p q)) (x' ⊗ₜ[ℂ] (y' ⊗ₜ[ℂ] power m r s)) =
      a x x' * (b y y' * (p*s-q*r)^m)) ∧
  ∀ A A' B B', Preserves a A A' → Preserves b B B' →
    ∀ g, Preserves c (move A B m g) (move A' B' m g)

def Symmetry (a : Pair L L) (ε : ℂ) : Prop := ∀ x y, a y x = ε * a x y

end TriplePairing
open TriplePairing

def TriplePairingStatement : Prop := ArthurPairingStatement → ArthurPowerStatement →
  ∀ {L R : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R]
    [FiniteDimensional ℂ L] [FiniteDimensional ℂ R] (m : ℕ),
    (∀ {L' R' : Type} [AddCommGroup L'] [Module ℂ L'] [AddCommGroup R'] [Module ℂ R']
      [FiniteDimensional ℂ L'] [FiniteDimensional ℂ R'] (a : Pair L L') (b : Pair R R'),
      a.IsPerfPair → b.IsPerfPair → ∃ c, Product m a b c) ∧
    ∀ (a : Pair L L) (b : Pair R R), a.IsPerfPair → b.IsPerfPair →
      ∃ c, Product m a b c ∧ ∀ ε δ, Symmetry a ε → Symmetry b δ → Symmetry c (ε * δ * (-1)^m)

end Langlands.Stabilization.StandardModel
