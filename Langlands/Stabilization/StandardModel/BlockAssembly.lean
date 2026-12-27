import Langlands.Stabilization.StandardModel.StandardBlocks
import Langlands.Stabilization.StandardModel.AdjointCoordinates

/-! # Assembly of the standard blocks in the adjoint action -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Data.Doubling TensorBlocks ArthurSlots StandardBlocks
open AdjointCoordinates FormAdjoint
open UnitaryAdjoint (rho tensor sign)
namespace BlockAssembly

/-- Dimensions of a multiplicity space and a parameter space, and the degree
of the corresponding plane power. -/
structure Size where
  mult : ℕ
  coeff : ℕ
  degree : ℕ

namespace Size
abbrev U (a : Size) := Fin a.mult
abbrev I (a : Size) := Fin a.coeff
abbrev V (a : Size) := Leg a.U a.I a.degree
abbrev single (a b : Size) := Single a.U b.U a.I b.I a.degree b.degree
abbrev double (a b : Size) := Double a.U b.U a.I b.I a.degree b.degree
abbrev pure (a : Size) (η : ℂ) := StandardBlocks.Pure a.U a.I a.degree η
abbrev mixed (a : Size) := Mixed a.U a.I a.degree
end Size

/-- Coordinates with both rectangle identities, including the exchanged action. -/
structure Off (a b : Size) where
  e : Coordinates a.I b.I a.degree b.degree
  rect : Rectangles a.U b.U e
  ordinary : Ordinary a.U b.U e
  paired : Paired a.U b.U e

/-- Coordinates with the two square identities. -/
structure On (a : Size) where
  e : Coordinates a.I a.I a.degree a.degree
  diag : Diagonals a.U e
  ordinary : Ordinary a.U a.U e
  exchange : Interchange a.U e
  powers : ∀ j : ArthurStandard.Slots a.degree a.degree,
    Odd (ArthurTensor.degree a.degree a.degree j + 1) ∧
      SimpleFactor (ArthurPower.rep (ArthurTensor.degree a.degree a.degree j))

variable {K : Type} [LinearOrder K]

abbrev Pairs (K : Type) [LinearOrder K] := {p : K × K // p.1 < p.2}

structure System (z : K → Size) where
  onBlock : ∀ k, On (z k)
  offBlock : ∀ p : Pairs K, Off (z p.val.1) (z p.val.2)

abbrev legs (z : K → Size) (k : K) := (z k).V
abbrev ClassicalSpace (z : K → Size) (η : ℂ) :=
  (∀ k, (z k).pure η) × (∀ p : Pairs K, (z p.val.1).single (z p.val.2))
abbrev UnitarySpace (z : K → Size) :=
  (∀ k, (z k).mixed) × (∀ p : Pairs K, (z p.val.1).double (z p.val.2))

variable {z : K → Size} (D : System z)

/-- Coordinates in the diagonal and upper blocks of a signed square. -/
def upper {η : ℂ} (hη : η * η = 1) : ClassicalSpace z η ≃ₗ[ℂ] Upper (legs z) η :=
  (LinearEquiv.piCongrRight fun i => ((D.onBlock i).diag.2 η hη).choose).prodCongr
    (LinearEquiv.piCongrRight fun p => (D.offBlock p).rect.1.choose)

abbrev AllBlocks (z : K → Size) :=
  (∀ i, Sq (legs z i)) × (∀ p : Pairs K,
    Matrix (legs z p.val.1) (legs z p.val.2) ℂ × Matrix (legs z p.val.2) (legs z p.val.1) ℂ)

/-- Coordinates in the diagonal and opposite blocks of the full matrix. -/
def allBlocks : UnitarySpace z ≃ₗ[ℂ] AllBlocks z :=
  (LinearEquiv.piCongrRight fun i => (D.onBlock i).diag.1.choose).prodCongr
    (LinearEquiv.piCongrRight fun p => (D.offBlock p).rect.2.choose)

abbrev Operators (z : K → Size) := ∀ i, Sq (legs z i)

/-- Relation between the independent blocks before and after an isometry. -/
def ClassicalAction {η : ℂ} (hη : η * η = 1) (A : Operators z)
    (x y : ClassicalSpace z η) : Prop :=
  (∀ i, ((upper D hη y).1 i).val = A i * ((upper D hη x).1 i).val * (A i)ᵀ) ∧
  ∀ p, (upper D hη y).2 p = A p.val.1 * (upper D hη x).2 p * (A p.val.2)ᵀ

/-- Relation for the two cosets of the unitary action. -/
def UnitaryAction (n : ℕ) (b : Bool) (A B : Operators z) (x y : UnitarySpace z) : Prop :=
  (∀ i, (allBlocks D y).1 i = A i *
    (if b then sign n • ((allBlocks D x).1 i)ᵀ else (allBlocks D x).1 i) * (B i)ᵀ) ∧
  ∀ p, (allBlocks D y).2 p = transform (A p.val.1) (B p.val.2) (A p.val.2) (B p.val.1)
    (StandardBlocks.twist b (sign n) ((allBlocks D x).2 p))

variable [Fintype K] {n : ℕ}

/-- Classical adjoint action in the independent blocks. -/
def ClassicalResult (C : Frame n (Σ k, legs z k)) : Prop :=
  ∀ (G : Subgroup (ComplexGL n)) (J : ComplexGL n) (η : ℂ), ClassicalGroup G J →
    J.valᵀ = (-η) • J.val → ∀ hη : η * η = 1,
    ∃ e : ClassicalSpace z η →ₗ[ℂ] FormAdjoint.Mat n, Function.Injective e ∧
      (∀ Y, CurveTangent G Y ↔ ∃ x, e x = Y) ∧
      ∀ (g : ComplexGL n) (A : Operators z), Preserves J g →
        Sends g C C (Matrix.blockDiagonal' A) → ∀ x y,
          g.val * e x * (g⁻¹).val = e y ↔ ClassicalAction D hη A x y

/-- Graph adjoint action with a common decomposition of the two frames. -/
def UnitaryResult (C E : Frame n (Σ k, legs z k)) : Prop :=
  ∃ e : UnitarySpace z →ₗ[ℂ] FormAdjoint.Mat (n+n), Function.Injective e ∧
    (∀ Y, CurveTangent (rho n).range Y ↔ ∃ x, e x = Y) ∧
    ∀ (g : ComplexGL n) (b : Bool) (A B : Operators z),
      Sends g (if b then E else C) C (Matrix.blockDiagonal' A) →
      Sends (UnitaryExtension.theta n g) (if b then C else E) E (Matrix.blockDiagonal' B) →
      ∀ x y, let u := if b then rho n g * swap n else rho n g
             u.val * e x * (u⁻¹).val = e y ↔ UnitaryAction D n b A B x y

end BlockAssembly
open BlockAssembly

/-- A common system of standard tensors for all block diagonal actions in
these bases, with the action tested on each independent block. -/
def BlockAssemblyStatement : Prop := StandardBlocksStatement → ArthurSlotsStatement →
  ArthurStandardStatement.{0,0} → ArthurPowerStatement → ArthurTensorStatement →
  MultiplicityTensorsStatement.{0,0,0,0} → TensorBlocksStatement.{0,0} →
  AdjointCoordinatesStatement → FormAdjointStatement → UnitaryAdjointStatement →
  ∀ {K : Type} [LinearOrder K] [Fintype K] (z : K → Size),
    ∃ D : System z, ∀ {n : ℕ} (C : Frame n (Σ k, legs z k)),
      ClassicalResult D C ∧ ∀ E : Frame n (Σ k, legs z k), UnitaryResult D C E

end Langlands.Stabilization.StandardModel
