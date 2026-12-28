import Langlands.Stabilization.StandardModel.MultiplicityGroup
import Langlands.Stabilization.StandardModel.SimpleBlocks
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Duality of simple multiplicity factors for the classical centralizers -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel
open MultiplicityGroup MultiplicityForms MultiplicitySplitting MultiplicityDuality
open SimpleBlocks TensorBlocks TensorDuality
namespace MultiplicityBlocks

universe u

/-- A slot with coordinates indexed by the multiplicity of a standard block. -/
inductive Leg (d : Shape) (n : ℕ) where
  | orth (i : Fin d.o) (e : Fin (d.orth i) ≃ Fin n)
  | symp (i : Fin d.s) (e : (Fin (d.symp i) ⊕ Fin (d.symp i)) ≃ Fin n)
  | linear (i : Fin d.p) (t : Bool) (e : Fin (d.linear i) ≃ Fin n)

namespace Leg
variable {d : Shape} {n : ℕ} {G : Type u} [Group G]

def bar : Leg d n → Leg d n
  | .linear i t e => .linear i (!t) e
  | a => a

def slot : Leg d n → d.Slot
  | .orth i _ => d.O i
  | .symp i _ => d.Sp i
  | .linear i t _ => d.genLeg i t

def index : (a : Leg d n) → d.V a.slot ≃ Fin n
  | .orth _ e => e
  | .symp _ e => e
  | .linear _ _ e => e

def sign : Leg d n → ℂ
  | .symp _ _ => -1
  | _ => 1

def gram : Leg d n → Matrix (Fin n) (Fin n) ℂ
  | .symp i e => Matrix.reindex e e (d.J i)
  | _ => 1

def action (a : Leg d n) (A : d.Action G) : Rep G (Fin n) :=
  (Units.mapEquiv (Matrix.reindexRingEquiv ℂ a.index).toMulEquiv).toMonoidHom.comp (A a.slot)

def Compatible (a : Leg d n) (A : d.Action G) : Prop :=
  a.bar.bar = a ∧ a.sign * a.sign = 1 ∧
  (∃ P, P.val = a.gram ∧ Dual (a.action A) (a.bar.action A) P ∧ P.valᵀ = a.sign • P.val) ∧
  (∀ g, mat (a.action A) g = Matrix.reindex a.index a.index (mat (A a.slot) g)) ∧
  ∀ [TopologicalSpace G] [IsTopologicalGroup G], Continuous (A a.slot) → Continuous (a.action A)
end Leg

variable {G : Type u} [Group G] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def MatchedSplit (b : Form I J) (A : Rep G I) (B : Rep G J) (C : Rep G I) (D : Rep G J)
    (S : Space I J) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (x : Split A B S K) (y : Split C D S K),
    ∀ k, DualBlock b (x.a k) (y.a k)

def InternalSplit (b : Form I J) (A : Rep G I) (B : Rep G J) (S : Space I J) (ε : ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (x : Split A B S K) (r : K → K),
    Function.Involutive r ∧ ∀ k, DualBlock b (x.a k) (x.a (r k)) ∧
      (r k = k → FixedBlock b (x.a k) ε)

variable {d : Shape} {m n : ℕ} (A : d.Action G)

def Rectangles (a : Leg d m) (b : Leg d n) : Prop :=
  MatchedSplit (pair a.gram b.gram) (a.action A) (b.action A) (a.bar.action A) (b.bar.action A) ⊤ ∧
  (a.bar = a → b.bar = b →
    InternalSplit (pair a.gram b.gram) (a.action A) (b.action A) ⊤ (a.sign * b.sign))

def Squares (a : Leg d m) : Prop := ∀ η : ℂ, η * η = 1 →
  MatchedSplit (pair a.gram a.gram) (a.action A) (a.action A) (a.bar.action A) (a.bar.action A)
    (Signed (Fin m) η) ∧ (a.bar = a →
    InternalSplit (pair a.gram a.gram) (a.action A) (a.action A) (Signed (Fin m) η) 1)

def Exchanged (a : Leg d m) : Prop :=
  InternalSplit (UnitaryDuality.cross a.gram a.gramᵀ) (a.action A) (a.bar.action A) ⊤ 1

end MultiplicityBlocks
open MultiplicityBlocks

universe u

def MultiplicityBlocksStatement : Prop := MultiplicityGroupStatement.{u} →
  MultiplicityFormsStatement.{u} → DualSplittingStatement.{u} → MultiplicitySplittingStatement.{u} →
  MultiplicityDualityStatement.{u} → TensorDualityStatement.{0,0} → SimpleBlocksStatement.{u} →
  SimpleModelsStatement.{u} → TriplePairingStatement → ArthurPairingStatement →
  ArthurPowerStatement → ArthurTensorStatement → Planes ∧
  ∀ (d : Shape) {G : Type u} [Group G] (A : d.Action G), Shape.Presents A →
    ∀ {m : ℕ} (a : Leg d m), a.Compatible A ∧ Squares A a ∧ Exchanged A a ∧
      ∀ {n : ℕ} (b : Leg d n), Rectangles A a b

end Langlands.Stabilization.StandardModel
