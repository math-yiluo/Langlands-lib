import Langlands.Stabilization.StandardModel.MultiplicityBlocks
import Langlands.Stabilization.StandardModel.SummandInvolution

/-! # Simultaneous splitting of the multiplicity spaces of standard blocks -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.Stabilization.StandardModel
open MultiplicityGroup MultiplicityForms MultiplicitySplitting MultiplicityBlocks
open TensorBlocks SimpleBlocks SimpleModels TriplePairing
namespace MultiplicityFamily

universe u

/-- Multiplicity coordinates of a single block, possibly after projection to a sign. -/
structure Cell (d : Shape) where
  m : ℕ
  n : ℕ
  a : Leg d m
  b : Leg d n
  S : Space (Fin m) (Fin n)

variable {d : Shape} {m n : ℕ} {G : Type u} [Group G]

def rect (a : Leg d m) (b : Leg d n) : Cell d := ⟨m,n,a,b,⊤⟩

def square (a : Leg d m) (ε : ℂ) : Cell d := ⟨m,m,a,a,Signed (Fin m) ε⟩

def Fixed (c : Cell d) : Prop :=
  (∃ (m n : ℕ) (a : Leg d m) (b : Leg d n), c = rect a b ∧ a.bar = a ∧ b.bar = b) ∨
  (∃ (m : ℕ) (a : Leg d m) (ε : ℂ), c = square a ε ∧ ε * ε = 1 ∧ a.bar = a) ∨
  ∃ (m : ℕ) (a : Leg d m), c = rect a a.bar

def Matched (c c' : Cell d) : Prop :=
  (∃ (m n : ℕ) (a : Leg d m) (b : Leg d n), c = rect a b ∧ c' = rect a.bar b.bar) ∨
  ∃ (m : ℕ) (a : Leg d m) (ε : ℂ), c = square a ε ∧ c' = square a.bar ε ∧ ε * ε = 1

variable (A : d.Action G)

def Ready : Prop := ∀ {m : ℕ} (a : Leg d m), a.Compatible A ∧ Squares A a ∧ Exchanged A a ∧
  ∀ {n : ℕ} (b : Leg d n), Rectangles A a b

structure Choice (c : Cell d) where
  K : Type
  [finite : Fintype K]
  [dec : DecidableEq K]
  splitting : Split (c.a.action A) (c.b.action A) c.S K

attribute [instance] Choice.finite Choice.dec

variable {A} {c c' : Cell d}

abbrev Choice.model (f : Choice A c) := f.splitting.a

def Dual (f : Choice A c) (f' : Choice A c') (k : f.K) (l : f'.K) : Prop :=
  ∃ p : Pair (Vec (f.model k)) (Vec (f'.model l)), p.IsPerfPair ∧
    ∀ g, Preserves p (op (f.model k) g) (op (f'.model l) g)

def SignedDual (f : Choice A c) (k : f.K) : Prop :=
  ∃ p : Pair (Vec (f.model k)) (Vec (f.model k)), p.IsPerfPair ∧
    (∀ g, Preserves p (op (f.model k) g) (op (f.model k) g)) ∧ Symmetry p (c.a.sign * c.b.sign)

variable {I : Type} (C : I → Cell d) (f : ∀ i, Choice A (C i))

abbrev Indices := Σ i, (f i).K

def Partners (r : I → I) (D : Indices C f → Indices C f) : Prop :=
  Function.Involutive D ∧ ∀ i k, ∃ l, D ⟨i,k⟩ = ⟨r i,l⟩ ∧
    Dual (f i) (f (r i)) k l ∧ (D ⟨i,k⟩ = ⟨i,k⟩ → SignedDual (f i) k)

/-- One family of splittings works for all further tensor factors. -/
def Coordinates : Prop := ∀ (N : I → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)],
  ∃ e : ((i : I) → (k : (f i).K) → Vec ((f i).model k) ⊗[ℂ] N i) ≃ₗ[ℂ]
      ((i : I) → ↥(C i).S ⊗[ℂ] N i),
    ∀ i k x y, ∃ z : (C i).S, z.val = (((f i).model k).e x).val ∧
      (∀ v, v i = Pi.single k (x ⊗ₜ[ℂ] y) → e v i = z ⊗ₜ[ℂ] y) ∧
      ∀ v, v i = 0 → e v i = 0

end MultiplicityFamily
open MultiplicityFamily

universe u

def MultiplicityFamilyStatement : Prop := SummandInvolutionStatement.{0,max 1 u,0} →
  SimpleModelsStatement.{u} → ∀ {d : Shape} {G : Type u} [Group G] (A : d.Action G),
  Ready A → ∀ {I : Type} (r : I → I), Function.Involutive r → ∀ C : I → Cell d,
  (∀ i, r i = i → Fixed (C i)) → (∀ i, r i ≠ i → MultiplicityFamily.Matched (C i) (C (r i))) →
  ∃ (f : ∀ i, Choice A (C i)) (D : Indices C f → Indices C f),
    MultiplicityFamily.Partners C f r D ∧ MultiplicityFamily.Coordinates C f ∧
    ∀ [TopologicalSpace G] [IsTopologicalGroup G], (∀ s, Continuous (A s)) →
      ∀ i k, Continuous (((f i).model k).rho)

end Langlands.Stabilization.StandardModel
