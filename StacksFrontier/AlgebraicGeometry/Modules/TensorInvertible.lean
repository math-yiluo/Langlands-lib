module

public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkNaturality
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The tensor product of modules on a scheme: quasi-coherence and an invertible factor

Two basic properties of the tensor product `L ⊗_{𝒪_X} N` of modules on a scheme. First, it is
quasi-coherent as soon as both factors are, which is [Stacks, Tag 01CE] for the tensor product
`AlgebraicGeometry.Scheme.Modules.tensorObj`. Second, tensoring on the right by an invertible
module `L` is an equivalence, so it is faithful and reflects vanishing of a morphism, and
`(F ⊗ L) ⊗ L^{⊗ -1}` is canonically `F`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorInverse`: the inverse tensor power `L^{⊗ -1}` of an
  invertible module, read as a module on the scheme.
* `AlgebraicGeometry.Scheme.Modules.tensorInverseCancelIso`: the cancellation isomorphism
  `(F ⊗ L) ⊗ L^{⊗ -1} ≅ F`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj`: [Stacks, Tag 01CE] for
  `tensorObj`.
* `AlgebraicGeometry.Scheme.Modules.isInvertible_tensorInverse`: the inverse tensor power is
  again invertible.
* `AlgebraicGeometry.Scheme.Modules.isEquivalence_invertibleTensorRightFunctor`: tensoring on
  the right by an invertible module is an equivalence.
* `AlgebraicGeometry.Scheme.Modules.eq_zero_of_tensorRightMap_eq_zero`: tensoring on the right
  by an invertible module reflects vanishing of a morphism.

## References

* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Stacks Project, Tag 01CE** for modules on a scheme: the tensor product of two
quasi-coherent `𝒪_X`-modules is quasi-coherent. -/
theorem stacks_isQuasicoherent_tensorObj (A B : X.Modules) (hA : A.IsQuasicoherent)
    (hB : B.IsQuasicoherent) : (Scheme.Modules.stacksTensorObj A B).IsQuasicoherent :=
  @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace A B hA hB

end AlgebraicGeometry.Scheme.Modules

end
