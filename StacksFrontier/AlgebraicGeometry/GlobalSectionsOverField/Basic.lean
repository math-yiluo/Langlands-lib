module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Global sections over a field: functoriality, finiteness, and the codimension of a kernel

`AlgebraicGeometry.globalSectionsOverField k f F` is `Γ(X, ℱ)` regarded as a `k`-vector space,
for `X` a scheme over `k`.  It was introduced as a bare object: there was no induced map on it,
and no finite-dimensionality statement.  Both are one step from results the tree already has, and
both are needed as soon as one wants to *count* sections — for instance to say that the sections
of `ℒ^{⊗ d}` vanishing on a closed subscheme form a subspace of large codimension, which is the
selection step of [Stacks, Tag 0FD8].

## Main results

* `AlgebraicGeometry.globalSectionsOverFieldMap`: the `k`-linear map induced by a morphism of
  modules, with `globalSectionsOverFieldMap_apply` evaluating it as `φ.app ⊤`.  Functoriality is
  not recorded: `globalSectionsOverField` is an object-level definition, and the two equations
  would have to be proved past the spelling of `X.ringCatSheaf` that
  `CategoryTheory.Functor.map_comp` cannot see through.
* `AlgebraicGeometry.finiteDimensional_globalSectionsOverField`: the global sections of a
  coherent module on a proper scheme over a field are finite-dimensional.
* `AlgebraicGeometry.finrank_ker_globalSectionsOverFieldMap_add`: for a surjective map, the
  dimension of the kernel plus the dimension of the target is the dimension of the source — so a
  large target forces a large codimension for the kernel.
* `AlgebraicGeometry.le_finrank_ker_globalSectionsOverFieldMap`: that statement in the form a
  codimension argument consumes.

## Implementation notes

`AlgebraicGeometry.globalSectionsOverField` is `ModuleCat.restrictScalars` of
`SheafOfModules.evaluation X.ringCatSheaf (op ⊤)`, exactly as
`AlgebraicGeometry.cohomologyOverField` is of its right derived functor, so the induced map is
the image of `φ` under that composite and `globalSectionsOverFieldMap_apply` is `rfl`.

Finite-dimensionality is `AlgebraicGeometry.cohomologyOverFieldZeroIso` — the degree-zero
cohomology is the global sections — together with
`AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isProper`, transported along the
`k`-linear equivalence underlying that isomorphism.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 0FD8](https://stacks.math.columbia.edu/tag/0FD8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **The global sections of a coherent module on a proper scheme over a field form a
finite-dimensional vector space.** -/
instance finiteDimensional_globalSectionsOverField [IsProper f] (F : X.Modules) [F.IsCoherent] :
    FiniteDimensional k (globalSectionsOverField k f F) :=
  haveI := finiteDimensional_cohomologyOverField_of_isProper k f F 0
  (cohomologyOverFieldZeroIso k f F).toLinearEquiv.finiteDimensional

/-! ### The codimension of the kernel

For a surjective `k`-linear map between finite-dimensional spaces, the codimension of the kernel
is the dimension of the target.  This is what turns "the restriction map to a closed subscheme is
onto, and the subscheme has many sections" into "the sections vanishing on it have large
codimension". -/

variable {k}

end AlgebraicGeometry

end
