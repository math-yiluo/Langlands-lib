import Langlands.Stabilization.StandardModel.SimpleModels
import Langlands.Stabilization.StandardModel.TriplePairing
import Langlands.Stabilization.StandardModel.ArthurStandard

/-! # Splitting the centralizer factor in the plane slots of an adjoint block -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct Matrix
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter MultiplicitySplitting MultiplicityDuality MultiplicityForms
open ArthurTensor ArthurStandard TriplePairing SimpleModels
namespace SimpleBlocks

universe u
variable {G : Type u} [Group G] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {A C : Rep G I} {B D : Rep G J}
  {S T : Space I J} {K : Type} [Fintype K] [DecidableEq K]

/-- The plane label is unchanged in the splitting. The parameter space can depend on it. -/
def Coordinates (S : Space I J) {U : K → Space I J} (a : ∀ k, Model A B (U k)) : Prop :=
  ∀ (m n : ℕ) (R : Slots m n → Type) [∀ j, AddCommGroup (R j)] [∀ j, Module ℂ (R j)],
    ∃ f : ((j : Slots m n) → (k : K) → Block (Vec (a k)) (R j) (degree m n j)) ≃ₗ[ℂ]
        ((j : Slots m n) → Block ↥S (R j) (degree m n j)),
    ∀ (j : Slots m n) k (x : Vec (a k)) (y : R j) (v : ArthurPower.Space (degree m n j)),
      ∃ z : S, z.val = ((a k).e x).val ∧
        f (Pi.single j (Pi.single k (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] v)))) =
          Pi.single j (z ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] v))

structure Split (A : Rep G I) (B : Rep G J) (S : Space I J) (K : Type)
    [Fintype K] [DecidableEq K] where
  U : K → Space I J
  decomp : DualSplitting.Decomposes (mat A) (mat B) S U
  a : ∀ k, Model A B (U k)
  coords : Coordinates S a

abbrev op (a : Model A B S) (g : G) : Module.End ℂ (Vec a) := (a.rho g).val.mulVecLin

/-- Duality on a single pair of summands, valid for every paired parameter action. -/
def DualBlock (b : Form I J) (a : Model A B S) (c : Model C D T) : Prop :=
  Partners b a c ∧ ∀ (d : ℕ) {R R' : Type} [AddCommGroup R] [Module ℂ R]
    [AddCommGroup R'] [Module ℂ R'] [FiniteDimensional ℂ R] [FiniteDimensional ℂ R']
    (p : Pair R R'), p.IsPerfPair → ∃ q, Product d (form b a c) p q ∧
    ∀ (s : G) X X', Preserves p X X' → ∀ g, Preserves q
      (move (op a s) X d g) (move (op c s) X' d g)

/-- At a fixed point of duality the sign on the multiplicity space is inherited. -/
def FixedBlock (b : Form I J) (a : Model A B S) (ε : ℂ) : Prop :=
  Symmetry (form b a a) ε ∧ ∀ (d : ℕ) {R : Type} [AddCommGroup R] [Module ℂ R]
    [FiniteDimensional ℂ R] (p : Pair R R), p.IsPerfPair → ∃ q, Product d (form b a a) p q ∧
      ∀ δ, Symmetry p δ → Symmetry q (ε * δ * (-1)^d)

/-- The diagonal condition includes equal plane degrees on distinct dual legs. -/
def Planes : Prop := ∀ (m n : ℕ) (j : Slots m n),
  SimpleFactor (ArthurPower.rep (degree m n j)) ∧ (m = n → Odd (degree m n j + 1))

end SimpleBlocks
open SimpleBlocks

universe u

def SimpleBlocksStatement : Prop := SimpleModelsStatement.{u} → TriplePairingStatement →
  ArthurPairingStatement → ArthurPowerStatement → ArthurTensorStatement → Planes ∧
  ∀ {G : Type u} [Group G] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Rep G I) (B : Rep G J) (b : Form I J) (S : Space I J),
    (∀ (C : Rep G I) (D : Rep G J), Matched b A B C D S →
      ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (a : Split A B S K) (c : Split C D S K),
        ∀ k, DualBlock b (a.a k) (c.a k)) ∧
    ∀ ε, Internal b A B S ε → ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
      (a : Split A B S K) (d : K → K), Function.Involutive d ∧
        ∀ k, DualBlock b (a.a k) (a.a (d k)) ∧ (d k = k → FixedBlock b (a.a k) ε)

end Langlands.Stabilization.StandardModel
