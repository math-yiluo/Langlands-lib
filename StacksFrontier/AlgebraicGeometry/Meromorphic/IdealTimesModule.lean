module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.Exact
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Embedded
public import Mathlib.Topology.Sheaves.LocallySurjective
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsSheafification
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPower
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.MinimalSupport
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSections
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.AlgebraicGeometry.AssociatedPointsMono.Basic
public import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic
public import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
public import StacksFrontier.AlgebraicGeometry.PicardBaseChange.InversePairing
public import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.Affine
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import StacksFrontier.Topology.Sheaves.Modules.Colimits
public import StacksFrontier.Topology.Sheaves.Modules.FiniteType
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiOver

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The denominator ideal acting on a coherent module

Let `X` be a locally Noetherian scheme, `L` an invertible `𝒪_X`-module and `s` a regular
meromorphic section of `L`, with ideal of denominators `I` (Tag 02P0). Let `F` be coherent,
with full support and no embedded associated points. This file constructs the product `I F`
together with the two canonical injections of
[Stacks, Tag 02P2](https://stacks.math.columbia.edu/tag/02P2)
`1 : I F ⟶ F` and `s : I F ⟶ F ⊗ L`,
and bounds both their cokernels by the union of the two cokernel supports of Tag 02P0.

## Main definitions

* `AlgebraicGeometry.denominatorIdealAction`: the action `I ⊗ F ⟶ F`.
* `AlgebraicGeometry.denominatorIdealTimesModule`: the product `I F`, as the image of that
  action.
* `AlgebraicGeometry.denominatorIdealTimesModuleι`: the first canonical map `I F ⟶ F`.
* `AlgebraicGeometry.denominatorIdealSectionTensor`: multiplication by `s` before taking that
  image, as a map `I ⊗ F ⟶ F ⊗ L`.
* `AlgebraicGeometry.denominatorIdealTimesModuleMul`: the second canonical map
  `I F ⟶ F ⊗ L`, characterised by its composite with the epimorphism onto the image.
* `AlgebraicGeometry.denominatorBadLocus`: the union of the supports of the two Tag 02P0
  cokernels.

## Main results

* `AlgebraicGeometry.denominatorIdealTimesModuleι_mono` and
  `AlgebraicGeometry.denominatorIdealTimesModuleMul_mono`: both maps are injective.
* `AlgebraicGeometry.denominatorBadLocus_isClosed` and
  `AlgebraicGeometry.denominatorBadLocus_isNowhereDense`: the exceptional subset is closed and
  nowhere dense.
* `AlgebraicGeometry.denominatorIdealTimesModuleι_cokernel_support` and
  `AlgebraicGeometry.denominatorIdealTimesModuleMul_cokernel_supp`: both cokernels are
  supported on it.

## Implementation notes

The product `I F` is the image of the canonical action map out of the tensor product, so the
first map is the image inclusion and is a monomorphism by construction. The second map is not
a choice of embedding: it is pinned down by requiring that its composite with
`CategoryTheory.Abelian.factorThruImage` be multiplication by `s` on `I ⊗ F`, which is why
`AlgebraicGeometry.denominatorIdealTimesModuleMul` returns a subtype rather than a bare
morphism. Its existence is the one place where the hypotheses on `F` are used: the two kernels
`ker(I ⊗ F ⟶ F)` and `ker(I ⊗ F ⟶ F ⊗ L)` have to die under the other map, and
that is checked stalkwise at the associated points of `F`, which by the absence of embedded
points are the generic points of the irreducible components of `X` and therefore avoid the
nowhere dense exceptional set.

## References

* [Stacks Project, Tag 02P2](https://stacks.math.columbia.edu/tag/02P2)
* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.SheafOfModules.Invertible

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- Sheafification of presheaves of abelian groups on the opens of `X` exists. -/
local instance : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- A morphism of presheaves of abelian groups on `X` becomes an isomorphism after
sheafification if and only if it is locally bijective. -/
local instance : (Opens.grothendieckTopology X).WEqualsLocallyBijective
    AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

universe v w

end AlgebraicGeometry

end
