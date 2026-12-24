import Langlands.Stabilization.StandardModel.RootOrder
import Langlands.Stabilization.StandardModel.SpectralSign

/-! # Global normalization and the spectral sign -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology
open Filter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Parameter ParameterImage RootOrder SpectralSign

universe u v f

namespace NormalizingSign

variable {ι : Type} [Fintype ι] {Φ : Finset (ι → ℤ)} {w : Matrix ι ι ℤ}

/-- Constituents of the inverted relative root spaces. A dual pair can
occur at different roots and have different slopes along the chosen line. -/
structure Blocks (P : Type v) [Group P] (Φ : Finset (ι → ℤ)) (w : Matrix ι ι ℤ) where
  count : ℕ
  root : Fin count → ι → ℤ
  inverted : ∀ j, root j ∈ inversions Φ w
  slope : (ι → ℤ) → ℂ
  regular : ∀ j, slope (root j) ≠ 0
  m : Fin count → ℕ
  ρ : ∀ j, P →* ComplexGL (m j)
  n : Fin count → ℕ
  positive : ∀ j, 0 < n j
  dual : Fin count → Fin count
  involutive : Function.Involutive dual
  dimension : ∀ j, n (dual j) = n j
  standard : Fin count → Factor
  adjoint : ∀ j, (standard j).order = (standard (dual j)).order
  ε : Fin count → ℂ → ℂ
  equation : ∀ j, dual j = j → Equation (standard j) (ε j)

variable {P : Type v} [Group P] (B : Blocks P Φ w)

/-- The invariant line test for a constituent with trivial SL₂ factor. -/
def fixed (j : Fin B.count) : Prop :=
  ∃ x : Fin (B.m j) → ℂ, x ≠ 0 ∧ ∀ g, (B.ρ j g).val.mulVec x = x

/-- Pole and epsilon inputs on the self-dual factors, restricted to the
respective SL₂ dimensions in which they enter the calculation. -/
structure Inputs : Prop where
  pole : ∀ j, B.dual j = j → B.n j = 1 →
    (B.standard j).order 2 = if fixed B j then -1 else 0
  orthogonal : ∀ j, B.dual j = j → Even (B.n j) → ¬SymplecticFactor (B.ρ j) →
    B.ε j (1 / 2) = 1

def minus : Finset (Fin B.count) := Finset.univ.filter fun j =>
  B.dual j = j ∧ Even (B.n j) ∧ SymplecticFactor (B.ρ j) ∧ B.ε j (1 / 2) = -1

def ordinary : Finset (Fin B.count) := Finset.univ.filter fun j =>
  B.dual j = j ∧ B.n j = 1 ∧ fixed B j

/-- The quotient after applying the global functional equation and
restricting the parameter to a regular line through zero. -/
def value (z : ℂ) : ℂ := ∏ j, ratio (B.standard j) (B.standard (B.dual j)) (B.n j)
  (B.slope (B.root j) * z)

def Product : Prop := ∀ {P : Type v} [Group P] {ι : Type} [Fintype ι]
    {Φ : Finset (ι → ℤ)} {w : Matrix ι ι ℤ} (B : Blocks P Φ w), Inputs B →
    Tendsto (value B) (𝓝[≠] 0) (𝓝 ((-1 : ℂ) ^ (minus B).card * (-1 : ℂ) ^ (ordinary B).card))

/-- The ordinary sign comparison with the analytic value on the regular line.
The weight counts identify the two selected sets in the root decomposition. -/
def Comparison : Prop :=
  ∀ (ha : AdjointSignStatement.{u,v,f})
    {F : Type f} [Field F] [NumberField F] {W : Type u} [Group W] {L : MatrixLGroup W}
    {P : Type v} [Group P] {ψ : ParameterImage L P} {A : ψ.AdjointBasis}
    (R : RootNumbers A F) (s : ψ.centralizer) {ι : Type} [Fintype ι]
    (Φ Ψ : Finset (ι → ℤ)) (w : Matrix ι ι ℤ) (D : Family R s Φ w)
    (B : Blocks P Φ w) (r : ℂ), Inputs B →
    (∀ α ∈ inversions Φ w, ((minus B).filter fun j => B.root j = α).card = mult D α) →
    Set.BijOn B.root (ordinary B) (inversions Ψ w) →
    Tendsto (value B) (𝓝[≠] 0) (𝓝 r) →
    r * leviSign D = (((ha R).1.exists.choose (ψ.proj s) : ℤ) : ℂ) * (rootSign Ψ w : ℂ)

end NormalizingSign

/-- The expansion of the normalizing factor and its application to the
ordinary spectral sign. -/
def NormalizingSignStatement : Prop := RootOrderStatement →
  NormalizingSign.Product.{v} ∧ (SpectralSignStatement.{u,v,f} → NormalizingSign.Comparison.{u,v,f})

end Langlands.Stabilization.StandardModel
