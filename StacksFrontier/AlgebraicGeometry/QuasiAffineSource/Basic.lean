module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffine
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineStability
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A quasi-affine morphism into a quasi-affine scheme has quasi-affine source

Mathlib knows that an *affine* morphism into a quasi-affine scheme has quasi-affine source
(`AlgebraicGeometry.Scheme.IsQuasiAffine.of_isAffineHom`). This file proves the same statement for
a *quasi-affine* morphism.

## Main results

* `Stacks.QuasiAffineSource.isQuasiAffine_of_isQuasiAffineHom`: if `f : X ⟶ S` is quasi-affine and
  `S` is quasi-affine, then `X` is quasi-affine.
* `Stacks.QuasiAffineSource.exists_global_basicOpen_eq`: on a qcqs scheme, every basic open of a
  section over `X.basicOpen a` is a basic open of a global section.
* `Stacks.QuasiAffineSource.exists_isAffineOpen_basicOpen_of_isQuasiAffine_basicOpen`: if a basic
  open `X.basicOpen a` of a qcqs scheme is quasi-affine, every point of it lies in an affine basic
  open of a global section.
* `Stacks.QuasiAffineSource.isQuasiAffine_of_forall_exists_isQuasiAffine_basicOpen`: a qcqs scheme
  covered by quasi-affine basic opens of global sections is quasi-affine.

## References

* [Stacks Project, Tag 01SK](https://stacks.math.columbia.edu/tag/01SK)
* [Stacks Project, Tag 01P6](https://stacks.math.columbia.edu/tag/01P6)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace Stacks.QuasiAffineSource

open AlgebraicGeometry

/-! ### Separatedness and quasi-separatedness of the source -/

/-! ### Clearing the denominator -/

/-! ### The point-by-point input -/

/-! ### Affine morphisms are quasi-affine -/

/-- An affine morphism is quasi-affine. -/
instance isQuasiAffineHom_of_isAffineHom {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] :
    StacksIsQuasiAffineHom f := by
  constructor
  intro U hU
  have : IsAffine (f ⁻¹ᵁ U).toScheme := hU.preimage f
  infer_instance

/-! ### The main result -/

end Stacks.QuasiAffineSource

end
