import Mathlib.Topology.NoetherianSpace

/-!
# Finite irreducible stratifications with the frontier condition

The order runs from the special stratum to the general stratum, as in Ngô (5.3.3).
-/

namespace Langlands.Topology

universe u v

/-- A finite partition into nonempty irreducible locally closed sets in which every
stratum closure is exactly the union of the strata below it. -/
structure FrontierStratification (X : Type u) [TopologicalSpace X] where
  Index : Type u
  [order : PartialOrder Index]
  [finite : Finite Index]
  label : X → Index
  irreducible : ∀ i, IsIrreducible {x | label x = i}
  locallyClosed : ∀ i, IsLocallyClosed {x | label x = i}
  frontier : ∀ i, closure {x | label x = i} = {x | label x ≤ i}

attribute [instance] FrontierStratification.order FrontierStratification.finite

/-- A property of subsets holds on a nonempty open piece of each irreducible
closed set and survives passing to smaller nonempty open pieces there. -/
def HoldsOnGenericPieces {X : Type u} [TopologicalSpace X] (P : Set X → Prop) : Prop :=
  ∀ Z : Set X, IsClosed Z → IsIrreducible Z →
    ∃ U : Set X, IsOpen U ∧ (Z ∩ U).Nonempty ∧
      ∀ V : Set X, IsOpen V → V ⊆ U → (Z ∩ V).Nonempty → P (Z ∩ V)

/-- The Noetherian refinement step of (5.3.3) and the topological consequences
for lower unions, monotone invariants and the generic stratum. -/
def FrontierStratificationStatement : Prop :=
  (∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
      (P : Set X → Prop), HoldsOnGenericPieces P →
      ∃ S : FrontierStratification X, ∀ i, P {x | S.label x = i}) ∧
  (∀ (X : Type u) [TopologicalSpace X] (S : FrontierStratification X),
    (∀ L : Set S.Index, IsClosed (S.label ⁻¹' L) ↔ IsLowerSet L) ∧
    (∀ (I : Type v) [PartialOrder I] (f : S.Index → I), Monotone f →
      ∀ i, IsClosed {x | f (S.label x) ≤ i} ∧ IsLocallyClosed {x | f (S.label x) = i}) ∧
    (IrreducibleSpace X → ∃ i, IsTop i ∧ IsOpen {x | S.label x = i} ∧
      Dense {x | S.label x = i}))

end Langlands.Topology
