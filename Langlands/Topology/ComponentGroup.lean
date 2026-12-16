import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.Exact.Basic

/-! # Connected components of groups with continuous translations -/

universe u v

namespace Langlands.Topology

open _root_.Topology

variable (G : Type u) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The connected component relation is multiplicative by separate continuity. -/
def componentCongruence : Con G where
  toSetoid := connectedComponentSetoid G
  mul' {w x y z} hw hy := by
    apply ConnectedComponents.coe_eq_coe.mp
    have h₁ := congrArg (continuous_mul_const y).connectedComponentsMap
      (ConnectedComponents.coe_eq_coe.mpr hw)
    have h₂ := congrArg (continuous_const_mul x).connectedComponentsMap
      (ConnectedComponents.coe_eq_coe.mpr hy)
    exact h₁.trans h₂

/-- The group of connected components, with the same quotient as `ConnectedComponents`. -/
abbrev ComponentGroup := (componentCongruence G).Quotient

/-- Send a group element to its connected component. -/
def componentProjection : G →* ComponentGroup G := (componentCongruence G).mk'

variable {G} {H : Type v} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]

/-- The homomorphism induced on component groups. -/
def componentMap (f : G →* H) (hf : Continuous f) : ComponentGroup G →* ComponentGroup H :=
  (componentCongruence G).lift ((componentProjection H).comp f) (by
    intro x y hxy
    exact congrArg hf.connectedComponentsMap (ConnectedComponents.coe_eq_coe.mpr hxy))

/-- A quotient map with open identity component in the source induces an exact
sequence on components starting with the point kernel. A surjective homomorphism
with open preconnected kernel identifies the target group with the components. -/
def ComponentGroupStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G],
    Function.Surjective (componentProjection G) ∧
    ((componentProjection G).ker : Set G) = connectedComponent (1 : G) ∧
    (∀ (H : Type v) [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
      (f : G →* H) (hf : IsQuotientMap f), IsOpen (connectedComponent (1 : G)) →
      Function.Surjective (componentMap f hf.continuous) ∧
      Function.MulExact ((componentProjection G).comp f.ker.subtype)
        (componentMap f hf.continuous)) ∧
    (∀ (B : Type v) [Group B] (g : G →* B), Function.Surjective g →
      IsOpen (g.ker : Set G) → IsPreconnected (g.ker : Set G) →
      ∃! e : ComponentGroup G ≃* B, ∀ x, e (componentProjection G x) = g x)

end Langlands.Topology
