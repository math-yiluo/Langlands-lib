import Langlands.Stabilization.StandardModel.ParameterImage
import Langlands.Global.AdelicGroupLocalPoints
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The sign character from the adjoint decomposition -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Parameter
universe u v f

variable {H : Type*} [Group H] {m : ℕ}

/-- A complex matrix representation with no proper nonzero invariant subspace. -/
def SimpleFactor (ρ : H →* ComplexGL m) : Prop :=
  ∀ U : Submodule ℂ (Fin m → ℂ), (∀ h, ∀ x ∈ U, (ρ h).val.mulVec x ∈ U) →
    U = ⊥ ∨ U = ⊤

/-- Preservation of a nondegenerate alternating form. -/
def SymplecticFactor (ρ : H →* ComplexGL m) : Prop :=
  ∃ J : ComplexGL m, J.val.transpose = -J.val ∧
    ∀ h, (ρ h).val.transpose * J.val * (ρ h).val = J.val

/-- Coordinates adapted to a symplectic form on a multiplicity space. -/
def SymplecticCoordinates (ρ : H →* ComplexGL m) : Prop :=
  ∃ (r : ℕ) (e : Fin m ≃ Fin r ⊕ Fin r), ∀ h,
    Matrix.reindex e e (ρ h).val ∈ Matrix.symplecticGroup (Fin r) ℂ

/-- Complex tangent vectors to a matrix group at its identity. -/
def CurveTangent {n : ℕ} (G : Subgroup (ComplexGL n)) (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ a : ℂ → G, a 0 = 1 ∧ ∀ i j, HasDerivAt (fun t => (a t).val.val i j) (X i j) 0

namespace ParameterImage

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P)

/-- One tensor summand of the adjoint action. Copies with common `μ, ν` may
be grouped into the multiplicity space of the centralizer. -/
structure AdjointFactor where
  l : ℕ+
  m : ℕ+
  n : ℕ+
  lam : ψ.centralizer →* ComplexGL l
  mu : P →* ComplexGL m
  nu : SL₂ →* ComplexGL n
  simpleMu : SimpleFactor mu
  simpleNu : SimpleFactor nu
  continuousLam : Continuous lam
  forms : SymplecticFactor mu →
    (nu (-1) = 1 ∧ SymplecticCoordinates lam) ∨
    (nu (-1) = -1 ∧ ∃ J : ComplexGL l, J.val.transpose = J.val ∧
      ∀ s, (lam s).val.transpose * J.val * (lam s).val = J.val)

variable {ψ}

abbrev AdjointFactor.Coords (A : ψ.AdjointFactor) := Fin A.l × Fin A.m × Fin A.n

/-- A basis of the Lie algebra in tensor coordinates. Conjugation by the
centralizer and by the parameter specifies the two commuting actions. -/
structure AdjointBasis (ψ : ParameterImage L P) where
  count : ℕ
  factor : Fin count → ψ.AdjointFactor
  vec : ∀ k, (factor k).Coords → Matrix (Fin L.n) (Fin L.n) ℂ
  tangent : ∀ k i, CurveTangent L.dual (vec k i)
  independent : LinearIndependent ℂ (fun p : Σ k, (factor k).Coords => vec p.1 p.2)
  spans : ∀ X, CurveTangent L.dual X → X ∈ Submodule.span ℂ
    (Set.range (fun p : Σ k, (factor k).Coords => vec p.1 p.2))
  centralizer_action : ∀ k (s : ψ.centralizer) i j b,
    s.val.val * vec k (i,j,b) * (s.val⁻¹).val =
      ∑ a, ((factor k).lam s).val a i • vec k (a,j,b)
  parameter_action : ∀ k (p : P) (h : SL₂) i j b,
    (ψ.matrix (p,h)).val * vec k (i,j,b) * ((ψ.matrix (p,h))⁻¹).val =
      ∑ a, ∑ c, (((factor k).mu p).val a j * ((factor k).nu h).val c b) • vec k (i,a,c)

/-- Local central epsilon values on the source representations, with their
finite support on the factors of the adjoint action. -/
structure RootNumbers (A : ψ.AdjointBasis) (F : Type f) [Field F] [NumberField F] where
  localValue : Global.Place F → ∀ {m : ℕ}, (P →* ComplexGL m) → ℂ
  finite : ∀ k, Function.HasFiniteMulSupport (fun w => localValue w (A.factor k).mu)

namespace RootNumbers

variable {A : ψ.AdjointBasis} {F : Type f} [Field F] [NumberField F]
    (R : RootNumbers A F)

def root (k : Fin A.count) : ℂ := ∏ᶠ w, R.localValue w (A.factor k).mu

/-- Arthur (1.5.6)–(1.5.7) and Mok (2.5.5)–(2.5.6). -/
def selected : Finset (Fin A.count) :=
  Finset.univ.filter fun k => SymplecticFactor (A.factor k).mu ∧ R.root k = -1

/-- The additional minus condition in Arthur (4.6.4) and Mok (5.8.10). -/
def minus : Finset (Fin A.count) :=
  R.selected.filter fun k => (A.factor k).nu (-1) = -1

/-- The determinant product evaluated on the unbarred centralizer. -/
def value (s : ψ.centralizer) : ℂ := ∏ k ∈ R.selected, ((A.factor k).lam s).val.det

end RootNumbers

end ParameterImage

/-- Descent of the adjoint sign to components, the reduced product, and
triviality in the generic case. -/
def AdjointSignStatement : Prop :=
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {A : ψ.AdjointBasis}
    {F : Type f} [Field F] [NumberField F] (R : ParameterImage.RootNumbers A F),
    (∃! ε : ψ.Components →* ℤˣ, ∀ s, ((ε (ψ.proj s) : ℤ) : ℂ) = R.value s) ∧
    (∀ s, R.value s = ∏ k ∈ R.minus, ((A.factor k).lam s).val.det) ∧
    (ψ.Generic → R.minus = ∅ ∧ ∀ s, R.value s = 1)

end Langlands.Stabilization.StandardModel
