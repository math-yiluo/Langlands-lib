import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Multiplicity projection on one fibre of a Levi normalizer -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel
universe i k
namespace LeviProjection

variable {M : Type} (T : Type k) (r₀ : ℂ) (ε a : M → ℂ)

/-- One fixed lift of a lower discrete parameter, at one Weyl element and test.
The extension at the base point is prescribed only on the occurring part. -/
structure Packet where
  C : Type
  [group : Group C]
  [finite : Fintype C]
  e : C ≃ M
  I : Type i
  sign : C →* ℂ
  pairing : I → C →* ℂ
  ρ : I → M → ℂ
  mult : I → ℕ
  raw : I → T → ℂ
  normalized : I → T → ℂ
  lower : ∀ i, mult i = if ∀ x, sign x * pairing i x = 1 then 1 else 0
  extendSign : ∀ x, ε (e x) = sign x * ε (e 1)
  extendPairing : ∀ i x, ρ i (e x) = pairing i x * ρ i (e 1)
  canonical : ∀ i, mult i ≠ 0 → ε (e 1) * ρ i (e 1) = 1
  normal : ∀ i, mult i ≠ 0 → ∀ b, raw i b = r₀ * normalized i b
  character : ∀ m, HasSum (fun z : T × I => ρ z.2 m * normalized z.2 z.1) (a m)

attribute [instance] Packet.group Packet.finite

variable {T r₀ ε a} (P : Packet.{i} T r₀ ε a)

/-- The normalized trace paired with the extension at a horizontal index. -/
def Packet.term (m : M) (b : T) : ℂ := ∑' j, P.ρ j m * P.normalized j b

end LeviProjection

open LeviProjection

def LeviProjectionStatement : Prop :=
  ∀ {M : Type} [Fintype M] {T : Type k} {r₀ : ℂ} {ε a : M → ℂ} (P : Packet.{i} T r₀ ε a),
    (∀ j, (P.mult j : ℂ) = (Fintype.card M : ℂ)⁻¹ * ∑ m, ε m * P.ρ j m) ∧
    (∀ m, HasSum (P.term m) (a m)) ∧
    ∀ b, HasSum (fun j => (P.mult j : ℂ) * P.raw j b)
      ((Fintype.card M : ℂ)⁻¹ * ∑ m, r₀ * ε m * P.term m b)

end Langlands.Stabilization.StandardModel
