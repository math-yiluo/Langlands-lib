import Langlands.Stabilization.StandardModel.MultiplicityFamily

/-! # Refining standard tensor coordinates of the adjoint action -/

noncomputable section
set_option autoImplicit false
open scoped Matrix TensorProduct
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Generic Endoscopy.Parameter MultiplicityGroup MultiplicityFamily MultiplicityForms
open TriplePairing SimpleBlocks SimpleModels ArthurStandard ArthurTensor
namespace AdjointTensors

universe u v

/-- The parameter representation in one Clebsch–Gordan slot. -/
structure Label (P : Type v) [Group P] where
  m : ℕ
  n : ℕ
  j : Slots m n
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  σ : P →* Module.End ℂ V

attribute [instance] Label.add Label.mod Label.finite

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
  {d : Shape} {I : Type} [Fintype I] [DecidableEq I]

abbrev Label.power (b : Label P) := degree b.m b.n b.j

def Paired (b b' : Label P) : Prop := b.power = b'.power ∧
  ∃ p : Pair b.V b'.V, p.IsPerfPair ∧ ∀ t, Preserves p (b.σ t) (b'.σ t)

def Polarized (c : Cell d) (b : Label P) : Prop :=
  ∃ p : Pair b.V b.V, p.IsPerfPair ∧ (∀ t, Preserves p (b.σ t) (b.σ t)) ∧
    ∃ ε, Symmetry p ε ∧ c.a.sign * c.b.sign * ε * (-1)^b.power = 1

variable (ψ : ParameterImage L P) (A : d.Action ψ.centralizer) (C : I → Cell d) (B : I → Label P)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Whole := (i : I) → Block ↥(C i).S (B i).V (B i).power

def conjugate (s : ψ.centralizer) (t : P) (g : SL₂) (Y : Mat L.n) : Mat L.n :=
  let a := s.val * ψ.matrix (t,g)
  a.val * Y * (a⁻¹).val

def Parametrizes {X : Type} [AddCommGroup X] [Module ℂ X] (L : MatrixLGroup W)
    (e : X →ₗ[ℂ] Mat L.n) : Prop := Function.Injective e ∧
  ∀ Y, CurveTangent L.dual Y ↔ ∃ x, e x = Y

/-- Action before splitting the multiplicity factors. -/
def BlockAction (e : Whole C B →ₗ[ℂ] Mat L.n) : Prop :=
  ∀ (i : I) (s : ψ.centralizer) (t : P) (g : SL₂) (x : (C i).S) (y : (B i).V)
    (v : ArthurPower.Space (B i).power), ∃ z : (C i).S,
      z.val = mat ((C i).a.action A) s * x.val * (mat ((C i).b.action A) s)ᵀ ∧
      conjugate ψ s t g (e (Pi.single i (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] v)))) =
        e (Pi.single i (z ⊗ₜ[ℂ] ((B i).σ t y ⊗ₜ[ℂ] act _ g v)))

variable {ψ A} (f : ∀ i, Choice A (C i))

abbrev Part (i : I) (k : (f i).K) := Block (Vec ((f i).model k)) (B i).V (B i).power
abbrev Pieces := (i : I) → (k : (f i).K) → Part C B f i k

def tensorAction (i : I) (k : (f i).K) (s : ψ.centralizer) (t : P) (g : SL₂) :
    Module.End ℂ (Part C B f i k) := move (op ((f i).model k) s) ((B i).σ t) (B i).power g

def Refines (e : Whole C B →ₗ[ℂ] Mat L.n) (u : Pieces C B f →ₗ[ℂ] Mat L.n) : Prop :=
  ∀ i k x y v, ∃ z : (C i).S, z.val = (((f i).model k).e x).val ∧
    u (Pi.single i (Pi.single k (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] v)))) = e (Pi.single i (z ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] v)))

def TensorAction (u : Pieces C B f →ₗ[ℂ] Mat L.n) : Prop :=
  ∀ i k (s : ψ.centralizer) (t : P) (g : SL₂) (w : Part C B f i k),
    conjugate ψ s t g (u (Pi.single i (Pi.single k w))) =
      u (Pi.single i (Pi.single k (tensorAction C B f i k s t g w)))

def Duality (D : Indices C f → Indices C f) : Prop := ∀ i k,
  let l := D ⟨i,k⟩
  (∃ p : Pair (Part C B f i k) (Part C B f l.1 l.2), p.IsPerfPair ∧
    ∀ s t g, Preserves p (tensorAction C B f i k s t g) (tensorAction C B f l.1 l.2 s t g)) ∧
  (l = ⟨i,k⟩ → ∃ p : Pair (Part C B f i k) (Part C B f i k), p.IsPerfPair ∧ Symmetry p 1 ∧
    ∀ s t g, Preserves p (tensorAction C B f i k s t g) (tensorAction C B f i k s t g))

def Factors : Prop := ∀ i k, SimpleFactor ((f i).model k).rho ∧ Continuous ((f i).model k).rho ∧
  SimpleFactor (ArthurPower.rep (B i).power) ∧ ((B i).m = (B i).n → Odd ((B i).power + 1))

end AdjointTensors
open AdjointTensors

universe u v

def AdjointTensorsStatement : Prop := MultiplicityFamilyStatement.{0} →
  SummandInvolutionStatement.{0,1,0} → SimpleModelsStatement.{0} → TriplePairingStatement →
  ArthurPairingStatement → ArthurPowerStatement → Planes →
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) {d : Shape} (A : d.Action ψ.centralizer), Ready A →
  (∀ s, Continuous (A s)) → ∀ {I : Type} [Fintype I] [DecidableEq I] (r : I → I),
  Function.Involutive r → ∀ (C : I → Cell d) (B : I → Label P),
  (∀ i, r i = i → Fixed (C i) ∧ Polarized (C i) (B i)) →
  (∀ i, r i ≠ i → MultiplicityFamily.Matched (C i) (C (r i))) → (∀ i, Paired (B i) (B (r i))) →
  ∀ e : Whole C B →ₗ[ℂ] Mat L.n, Parametrizes L e → BlockAction ψ A C B e →
    ∃ (f : ∀ i, Choice A (C i)) (D : Indices C f → Indices C f) (u : Pieces C B f →ₗ[ℂ] Mat L.n),
      MultiplicityFamily.Partners C f r D ∧ Factors C B f ∧ Parametrizes L u ∧
      Refines C B f e u ∧ TensorAction C B f u ∧ Duality C B f D

end Langlands.Stabilization.StandardModel
