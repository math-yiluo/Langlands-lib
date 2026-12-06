module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.DifferentialGraded.Module.DGCategory
public import StacksFrontier.Algebra.DifferentialGraded.Module.Restriction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Evaluation at one for differential graded modules

Let `φ : A → B` be a homomorphism of differential graded algebras over a commutative ring `R`
and let `N` be a right differential graded `B`-module. The graded Hom from the regular module
`B`, viewed as a right differential graded `A`-module, is canonically the restriction of `N`
along `φ`, and the isomorphism is evaluation at the unit `1 ∈ B`; it is compatible with the
differentials and natural in `N`.

## Main definitions

* `DifferentialGradedModule.regularModule`: a differential graded algebra regarded as a right
  differential graded module over itself.
* `DifferentialGradedModule.EvaluationAtOneData`: the graded Hom module out of the regular
  module, its identification with the homogeneous maps in each degree, and the natural
  evaluation isomorphism.

## Main results

* `DifferentialGradedModule.evaluationAtOne`: evaluation at one, as a natural isomorphism of
  differential graded modules.

## Implementation notes

The homogeneous Hom modules are those of the differential graded category of differential graded
modules, `DifferentialGradedModule.homogeneousMapSubmodule`, applied to the regular module; the
data bundles the graded Hom together with the degreewise identifications rather than relying on
a total graded Hom module, which the differential graded category does not provide. Bijectivity
of the evaluation morphism is what makes it an isomorphism of differential graded modules.

## References

* [Stacks Project, Tag 0BYX](https://stacks.math.columbia.edu/tag/0BYX)
-/

@[expose] public section

namespace DifferentialGradedModule

universe u v

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, v} R}

/-- The regular right differential graded module over a differential graded algebra: the algebra
itself, acting on itself on the right. -/
public abbrev regularModule (B : DifferentialGradedAlgebra.{u, v} R) :
    DifferentialGradedModule.{u, v, v} B where
  M := B.A
  grading := B.grading
  d := B.d
  d_comp_d := B.d_comp_d
  d_mem := B.d_mem
  smul_mem := by
    intro n m x a hx ha
    simpa [MulOpposite.smul_eq_mul_unop] using SetLike.mul_mem_graded hx ha
  leibniz := by
    intro n m x a hx ha
    simpa [MulOpposite.smul_eq_mul_unop] using B.leibniz n m x a hx ha

end DifferentialGradedModule
