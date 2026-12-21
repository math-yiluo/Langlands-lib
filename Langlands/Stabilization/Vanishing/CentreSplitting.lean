import Langlands.Endoscopy.Weighted.RealDualTorus
import Langlands.Stabilization.Geometric.LeviCharacter
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The dual centres of a contributing Levi tuple -/

noncomputable section

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Vanishing

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- The diagonal map on quotients of the real Levi space. -/
def splittingDiagonal (U : Submodule ℝ E) (W : ι → Submodule ℝ E) (inc : ∀ i, U ≤ W i) :
    (E ⧸ U) →ₗ[ℝ] ∀ i, E ⧸ W i :=
  LinearMap.pi fun i => U.mapQ (W i) LinearMap.id (inc i)

/-- Real directions of the fixed centres in a common complex dual torus.
`E`, `U` and `W i` model the directions for `R`, `G` and `L i` before
projection to the given root datum. This allows the central directions of
`G` to disappear on passing to the simply connected cover of the derived group. -/
structure CentreChart (D : BasedDatum.{0,0,0}) (U : Submodule ℝ E) (W : ι → Submodule ℝ E) where
  G : Subgroup (DualTorus D)
  R : Subgroup (DualTorus D)
  L : ι → Subgroup (DualTorus D)
  leL : ∀ i, G ≤ L i
  leR : ∀ i, L i ≤ R
  algebraicG : IsTorusKernel D G
  algebraicR : IsTorusKernel D R
  algebraicL : ∀ i, IsTorusKernel D (L i)
  coord : E →ₗ[ℝ] DualDirections D
  directionsR : LinearMap.range coord = torusDirections D R
  directionsG : (torusDirections D G).comap coord = U
  directionsL : ∀ i, (torusDirections D (L i)).comap coord = W i

/-- Finiteness for the full (possibly disconnected) fixed centres and
separation inside their identity components, as in Arthur, §9, pp. 117 and 126. -/
def CentreSplittingStatement (D : BasedDatum.{0,0,0}) (E : Type*) [AddCommGroup E]
    [Module ℝ E] (ι : Type*) [Nonempty ι] (U : Submodule ℝ E) (W : ι → Submodule ℝ E)
    (inc : ∀ i, U ≤ W i) (_split : Function.Bijective (splittingDiagonal U W inc))
    (C : CentreChart D U W) : Prop :=
  Finite (LeviCharacterQuotient C.L C.G) ∧
  ∀ i, dualNeutral D C.R ≤ dualNeutral D (C.L i) ⊔
    ⨅ j, ⨅ (_ : j ≠ i), dualNeutral D (C.L j)

end Langlands.Stabilization.Vanishing
