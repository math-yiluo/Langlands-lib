import Langlands.Stabilization.StandardModel.SigmaStatement

/-! # Translation in a torus coset -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

/-- The identity component of the fixed subgroup for conjugation by `s`. -/
def fixedTorus {n : ℕ} (T : Subgroup (ComplexGL n)) (s : ComplexGL n) :=
  neutral (T ⊓ Subgroup.centralizer {s})

/-- For a torus normalized by an element acting with finite order, every
point of the coset is torus-conjugate to a translate by the connected fixed torus. -/
def FixedTorusStatement : Prop :=
  ∀ {n : ℕ} (T : Subgroup (ComplexGL n)) (_ : TorusChart T) (s : ComplexGL n),
    s ∈ Subgroup.normalizer (T : Set _) →
    (∃ m : ℕ, 0 < m ∧ ∀ t ∈ T, s ^ m * t = t * s ^ m) →
    ∀ t ∈ T, ∃ u ∈ T, ∃ v ∈ fixedTorus T s, t * s = u * (v * s) * u⁻¹

end Langlands.Stabilization.StandardModel
