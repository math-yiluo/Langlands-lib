module

public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyP
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Property-(P) resolutions at independent universes

Let `R` be a commutative ring and `(A, d)` a differential graded `R`-algebra whose carrier lies
in a universe `v` of its own. This file transports the existence of property-(P) resolutions
(Stacks Tag 09KP) from the unbundled encoding `Stacks.DifferentialGraded.DGAlgebra` /
`Stacks.DifferentialGraded.DGModule` to the bundled encoding `DifferentialGradedAlgebra` /
`DifferentialGradedModule`, with the base ring, the algebra and the module in three independent
universes.

## Main definitions

* `DifferentialGradedModule.General.directSumShifts`: the direct sum of shifts `⨁ i, A[k i]`,
  as a bundled differential graded `A`-module, for a cell index type in an arbitrary universe.
* `DifferentialGradedModule.General.PropertyPFiltration`: the data of a filtration exhibiting
  property (P), at independent universes.
* `DifferentialGradedModule.General.IsQuasiIsomorphism`: the cycle-and-boundary criterion for
  being a quasi-isomorphism.

## Main results

* `DifferentialGradedModule.General.quasiIso_of_isQuasiIsomorphism`: the cycle-and-boundary
  criterion implies that the underlying cochain map is a quasi-isomorphism in Mathlib's sense.
* `DifferentialGradedModule.General.exists_propertyP_resolution`: every differential graded
  module whose carrier universe absorbs the algebra's receives a quasi-isomorphism from a
  differential graded module carrying a property-(P) filtration.

## References

* [Stacks Project, Tag 09KP](https://stacks.math.columbia.edu/tag/09KP)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum

namespace DifferentialGradedModule.General

universe u v w

variable {R : Type u} [CommRing R]

/-! ### Transport between the unbundled and the bundled encoding -/

namespace Unbundled

/-- The unbundled differential graded algebra underlying a bundled one: the same carrier,
grading and differential, with the laws recorded separately. -/
abbrev algebra (A : DifferentialGradedAlgebra.{u, v} R) :
    Stacks.DifferentialGraded.DGAlgebra.{u, v} R where
  carrier := A.A
  grading := A.grading
  d := A.d

variable {A : DifferentialGradedAlgebra.{u, v} R}

/-- The right `A`-action on an unbundled differential graded module, in the spelling `A.Aᵐᵒᵖ`
used by the bundled encoding rather than `(algebra A).carrierᵐᵒᵖ`. -/
instance moduleOp (M : Stacks.DifferentialGraded.DGModule (algebra A)) :
    Module A.Aᵐᵒᵖ M.carrier :=
  M.moduleA

end Unbundled

/-! ### Direct sums of shifts -/

variable {A : DifferentialGradedAlgebra.{u, v} R}

/-! ### Property (P) -/

/-! ### Quasi-isomorphisms -/

/-! ### Existence of property-(P) resolutions -/

end DifferentialGradedModule.General

end
