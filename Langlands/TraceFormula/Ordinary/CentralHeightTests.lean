import Langlands.TraceFormula.Ordinary.HeightDomainTests
import Langlands.Stabilization.Geometric.CentralHeightProof

/-! # The continuous test space on `G_V^Z` without a hypothesis on the centre

`centralHeight` shows that the image of `Z_V` lies in every component domain
`Z.domain V j`. Supplying it to `continuousGeometricTests` gives the continuous
`ζ_V⁻¹`-equivariant test space on the central height domain `G_V^Z` for every finite set `V`
of places containing the archimedean places, with no further input.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Geometric

namespace Langlands.TraceFormula.Ordinary

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}

/-- The image of `Z_V` under the central embedding lies in the component domain
`Z.domain V j`. -/
theorem embedAt_mem_domain (V : Finset (Place F)) (j : G.Indices V) (z : Z.Points V) :
    Z.embedAt V j z ∈ Z.domain V j :=
  (centralHeight Z).2.2.2 V j z

attribute [local instance] Component.pointTopology

variable (ζ : Z.Character) (V : Finset (Place F))

/-- The continuous test space on the central height domain `G_V^Z`: on each component domain,
the continuous `ζ_V⁻¹`-equivariant functions with compact support modulo the image of `Z_V`. -/
def centralGeometricTests (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    GeometricTests ζ V :=
  continuousGeometricTests ζ V (embedAt_mem_domain V) harch

theorem centralGeometricTests_eq (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hc : ∀ j z, Z.embedAt V j z ∈ Z.domain V j) :
    centralGeometricTests ζ V harch = continuousGeometricTests ζ V hc harch :=
  rfl

theorem mem_centralGeometricTests_space
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) {f : Z.Domain V → ℂ} :
    f ∈ (centralGeometricTests ζ V harch).space ↔
      Continuous f ∧ ∀ j, IsDomainEquivariant ζ V (embedAt_mem_domain V) j
          (fun x => f ⟨j, x⟩) ∧
        HasCompactSupportModulo (domainCenter V j) (fun x => f ⟨j, x⟩) :=
  mem_continuousGeometricTests_space ζ V (embedAt_mem_domain V) harch

end Langlands.TraceFormula.Ordinary
