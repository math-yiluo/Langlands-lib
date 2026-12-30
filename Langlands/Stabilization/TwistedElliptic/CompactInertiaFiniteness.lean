import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Bounded-index open subgroups tested on geometric adeles -/

noncomputable section
open scoped TensorProduct NumberField NumberField.AdeleRing Topology

namespace Langlands.Stabilization.TwistedElliptic
universe u

/-- Finiteness under a uniform family of local inertia tests on geometric adeles. -/
def CompactInertiaFinitenessStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (N : ℕ) (W : Set (Gal F)) (C : Set 𝔸[F])
    (D : Set (AlgebraicClosure F)), W ∈ 𝓝 1 → IsCompact C → D.Finite →
    {U : Subgroup (Gal F) | IsOpen (U : Set (Gal F)) ∧ U.index ≤ N ∧
      ∀ σ ∈ W, ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra F E]
        (e : GeomAdeles F →ₐ[F] E) (τ : E ≃ₐ[F] E) (V : ValuationSubring E),
        (∀ z, τ (e z) = e (Adelic.sigma σ z)) →
        (∀ x : V, ∃ y : V, (y : E) = τ x - x ∧ y ∈ IsLocalRing.maximalIdeal V) →
        (∀ a ∈ C, e (1 ⊗ₜ[F] a) ∈ V) → (∀ k ∈ D, e (k ⊗ₜ[F] 1) ∈ V) → σ ∈ U}.Finite

end Langlands.Stabilization.TwistedElliptic
