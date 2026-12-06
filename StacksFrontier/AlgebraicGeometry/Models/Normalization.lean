module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.StalkBaseChange
public import StacksFrontier.AlgebraicGeometry.Normalization.BaseChangeToCompletion
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.RingTheory.Excellent.Basic
public import StacksFrontier.RingTheory.GRing.Henselization
public import StacksFrontier.RingTheory.Regular.AscentAlongRegularRingHom
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The normalization of a model of a geometrically normal variety

Let `R` be a discrete valuation ring with fraction field `K` and let `X` be a model over `R` of a
`K`-scheme `V` which is geometrically normal, that is, a flat finite-type `R`-scheme together with
an identification of its generic fibre with `V`.  Three things are true of the normalization
`ν : X^ν → X`: it is a finite morphism, its base change to the completion `R^∧` is the
normalization of the base change of `X`, and the completion of the local ring of `X^ν` at every
point is a normal ring.

## Main results

* `Stacks.Models.isFinite_normalization_of_isModel`: the normalization of a model of a
  geometrically normal variety is finite.
* `Stacks.Models.exists_iso_baseChange_normalization_adicCompletion_of_isModel`: the base change
  of the normalization to `Spec R^∧` is the normalization of the base change of the model,
  compatibly with the two normalization morphisms.
* `Stacks.Models.isNormalRing_adicCompletion_stalk_normalization_of_isModel`: the completion of
  the local ring of the normalization at any point is normal.
* `Stacks.Models.isNormalRing_stalk`: the local rings of a normal scheme are normal rings. An
  auxiliary step of the above, exported because it is the library's only statement of this fact.

## Implementation notes

The first two assertions are the two halves of Tag 0BG9, specialized to the completion of a
discrete valuation ring: `isNormal_complementSpecialFiber_baseChange_adicCompletion` turns
geometric normality of the generic fibre into normality of the complement of the special fibre
after completion, which is exactly the hypothesis of
`isFinite_normalization_of_isNormal_complementSpecialFiber_completion` and of
`exists_iso_pullback_normalization_completion_of_isNormal_complementSpecialFiber`.  Only local
finite type and the generic-fibre identification of a model are used for these two; flatness and
quasi-compactness play no role, and the generic fibre need not be a variety.

Tag 0BG9 compares `X^ν ×_X Y` with the normalization of `Y = X ×_{Spec R} Spec R^∧`.  Since the
source statement speaks of the base change of `X^ν` to `Spec R^∧`, the comparison is transported
along the pasting isomorphism `X^ν ×_X (X ×_{Spec R} Spec R^∧) ≅ X^ν ×_{Spec R} Spec R^∧`; the
identity this needs is isolated as `pullbackRightPullbackFstIso_inv_snd_eq_map`.

For the third assertion the point `x ∈ X^ν` is separated into the two cases of the source proof,
according to whether it lies in the generic or in the special fibre.  Both reduce to: a normal
local ring essentially of finite type over an excellent ring has normal completion, because such a
ring is excellent, hence a G-ring, so the map to its completion is regular and normality ascends
along a regular map.  In the generic-fibre case the base is the local ring of `Spec R` at the zero
ideal, which is the fraction field of `R`; in the special-fibre case `R` itself need not be
excellent, so the point is moved to the base change `X^ν ×_{Spec R} Spec R^∧`, whose base
`R^∧` is a complete Noetherian local ring and therefore excellent, and whose local rings have the
same completions as those of `X^ν` at points of the special fibre (Tag 0BG5).  Normality of the
base-changed scheme is supplied by the second assertion.

## References

* [Stacks Project, Tag 0C2T](https://stacks.math.columbia.edu/tag/0C2T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.SemistableReduction

namespace Stacks.Models

universe u

/-! ### Auxiliary results -/

/-- The local rings of a normal scheme are normal rings. -/
theorem isNormalRing_stalk {Y : Scheme.{u}} (hY : IsNormal Y) (y : Y) :
    IsNormalRing (Y.presheaf.stalk y) := by
  let : IsDomain (Y.presheaf.stalk y) := hY.stalk_isDomain y
  let : IsIntegrallyClosed (Y.presheaf.stalk y) := hY.stalk_normal y
  exact IsNormalRing.of_isIntegrallyClosed _

/-! ### The normalization of a model -/

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

end Stacks.Models

end
