import Langlands.Stabilization.StandardModel.SigmaData

/-! # Ellipticity and the endoscopic weight on components acting by signs -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

universe i

/-- The identity component is covered by a torus with finite kernel. On its
coordinates a lift of the given component acts by the specified signs. -/
structure PlaneAction {n : ℕ} (G : Subgroup (ComplexGL n)) (s : ComplexGL n)
    {I : Type i} (x : I → ℤˣ) where
  mem : s ∈ G
  square : s ^ 2 ∈ neutral G
  torus : (I → ℂˣ) →* ComplexGL n
  continuous : Continuous torus
  image : torus.range = neutral G
  finite : Finite torus.ker
  action : ∀ z, s * torus z = torus (fun i => if x i = -1 then (z i)⁻¹ else z i) * s

/-- In the double-plane case the elliptic components act by inversion on
every coordinate. Each has just one elliptic class, with the indicated
centralizer and contribution to the endoscopic coefficient. -/
def TorusEllipticStatement : Prop :=
  ∀ {n : ℕ} (G : Subgroup (ComplexGL n)) (s : ComplexGL n) {I : Type i} [Finite I]
    (x : I → ℤˣ) (_ : PlaneAction G s x),
    (∀ t ∈ Component G s, Elliptic G t ↔ ∀ i, x i = -1) ∧
    ((∀ i, x i = -1) → ∀ t ∈ Component G s,
      componentOrder (cent G t) = 2 ^ Nat.card I ∧ neutral (cent G t) = ⊥ ∧
      ∃ g ∈ neutral G, g * s * g⁻¹ = t) ∧
    ∀ R, EllReps G (Component G s) R →
      R.card = (if ∀ i, x i = -1 then 1 else 0) ∧
      ∀ σ : Sigma, eWeight σ G R =
        if ∀ i, x i = -1 then ((2 : ℝ) ^ Nat.card I)⁻¹ * σ (n := n) ⊥ else 0

end Langlands.Stabilization.StandardModel
