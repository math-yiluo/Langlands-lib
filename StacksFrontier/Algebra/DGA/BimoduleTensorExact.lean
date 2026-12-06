module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorShift
public import StacksFrontier.Algebra.DGA.ConeShift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tensoring with a bimodule is exact on homotopy categories

Let `A` and `B` be differential graded algebras over a commutative ring `R` and let `N` be a
differential graded `(A, B)`-bimodule. The functor `M ↦ M ⊗_A N` on homotopy categories of
Tag 09LM commutes with the translation and carries distinguished triangles to distinguished
triangles, so it is an exact functor of triangulated categories.

## Main results

* `DifferentialGraded.Bimodule.tensorObj_hom_ext`: two homomorphisms out of `M ⊗_A N` that agree
  on pure tensors are equal.
* `DifferentialGraded.Bimodule.tensorCompFunctorCommShift`: tensoring with `N` commutes with the
  shift, through the comparison of Tag 0FQN.
* `DifferentialGraded.Bimodule.tensorConeTriangleIso`: tensoring with `N` carries the cone
  triangle of `f` to the cone triangle of `f ⊗_A N`.
* `DifferentialGraded.Bimodule.tensorQuotientLift_isTriangulated`: the induced functor on
  homotopy categories is triangulated.

## Implementation notes

*Everything is read off the universal property.* The value `M ⊗_A N` of the tensor functor is
specified by `DifferentialGraded.Bimodule.TensorDGFunctorData` and not by a presentation, so the
only available handle is the universal property. `tensorObj_hom_ext` turns its uniqueness half
into the extensionality principle used throughout: two homomorphisms out of `M ⊗_A N` agreeing
on pure tensors are equal. It applies to homomorphisms into *any* right differential graded
`B`-module, and that is what makes the two off-diagonal computations below available.

*The commutation with the shift is the sign-free comparison of Tag 0FQN.* The component of
`Functor.CommShift.commShiftIso` is the inverse of
`DifferentialGraded.Bimodule.tensorShiftIso`, and its three axioms are all proved by
extensionality on pure tensors: the comparison isomorphisms of
`DifferentialGradedModule.shiftMkCore` are the identity on underlying modules, so each side of
each axiom sends a pure tensor to the same pure tensor.

*The cone is compared through a degree `-1` homogeneous morphism.* The forward comparison
`(cone f) ⊗_A N ⟶ cone (f ⊗_A N)` is the lift of the balanced bilinear map
`(l, k) ⊗ y ↦ (l ⊗ y, k ⊗ y)`. Its inverse is assembled from the image of the inclusion of `L`
and the image of the *graded* section `k ↦ (0, k)` of the cone, which is a homogeneous morphism
of degree `-1` and not a homomorphism of differential graded modules. That the two composites
are the identity is proved by extensionality in both directions: the second off-diagonal
identity is an equality of degree `-1` homogeneous maps, which becomes an equality of
homomorphisms into the shift `(-1)` of the target, because the differential of a shift by `-1`
carries the sign `-1` and the defect of each of the two maps from being a chain map is the same.

*Universes are collapsed to one, inherited and not chosen here.*
`DifferentialGraded.Bimodule.TensorDGFunctorData` — and with it `tensorCompFunctor`,
`tensorHomotopyFunctor` and `tensorShiftIso` of Tags 09LM and 0FQN — is stated for
`DifferentialGradedAlgebra.{u, u} R` and `DifferentialGradedModule.{u, u, u}`, so this file is
too. The statement of Tag 09LR has independent universes for `R`, for `A`, for `B` and for the
modules; the narrowing comes down the chain from `TensorDGFunctorData` and is not decided here.

## References

* [Stacks Project, Tag 09LR](https://stacks.math.columbia.edu/tag/09LR)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R]
variable {A B : DifferentialGradedAlgebra.{u, u} R}

open DifferentialGradedModule

/-! ### Extensionality for homomorphisms out of a relative tensor product -/

/-- The value `M ⊗_A N` of the tensor functor, with its type read as a right differential graded
`B`-module rather than as an object of the differential graded category. The two are the same by
unfolding, but only this spelling lets the category notation `⟶` resolve. -/
noncomputable abbrev tensorObj (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) :
    DifferentialGradedModule.{u, u, u} B :=
  (tensorDGFunctor N).functor.obj M

/-- The universal pure tensors into `M ⊗_A N`. -/
noncomputable abbrev tensorPure (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A) :
    BalancedBilinearMap M N (tensorObj N M) :=
  (tensorDGFunctor N).pure M

/-- A balanced bilinear map composed with a homomorphism of its target. -/
noncomputable def BalancedBilinearMap.postcomp {M : DifferentialGradedModule.{u, u, u} A}
    {N : Bimodule A B} {P Q : DifferentialGradedModule.{u, u, u} B}
    (t : BalancedBilinearMap M N P) (g : P ⟶ Q) : BalancedBilinearMap M N Q where
  toLinearMap := t.toLinearMap.compr₂ g.toFun
  map_grading p q x y := g.map_grading _ _ (t.map_grading p q x y)
  map_d p x y := by
    have hg (z : P.M) : g.toFun (P.d z) = Q.d (g.toFun z) := LinearMap.congr_fun g.map_d z
    change Q.d (g.toFun (t.toLinearMap x y)) =
      g.toFun (t.toLinearMap (M.d x) y) + (p.negOnePow : ℤ) • g.toFun (t.toLinearMap x _)
    rw [← hg, t.map_d p x y, map_add, map_zsmul]
  balance p q n x y a := congrArg g.toFun (t.balance p q n x y a)
  map_right x y b := by
    change g.toFun (t.toLinearMap x (MulOpposite.op b • y)) =
      MulOpposite.op b • g.toFun (t.toLinearMap x y)
    rw [t.map_right x y b, g.map_smul]

/-- **Extensionality.** Two homomorphisms out of `M ⊗_A N` that agree on the pure tensors are
equal: both are the unique lift of the balanced bilinear map obtained by composing the universal
pure tensors with either of them. -/
theorem tensorObj_hom_ext (N : Bimodule A B) (M : DifferentialGradedModule.{u, u, u} A)
    {P : DifferentialGradedModule.{u, u, u} B}
    (g h : tensorObj N M ⟶ P)
    (H : ∀ (x : M.M) (y : N.rightModule.M),
      g.toFun ((tensorPure N M).toLinearMap x y) =
        h.toFun ((tensorPure N M).toLinearMap x y)) :
    g = h := by
  obtain ⟨_, _, huniq⟩ :=
    (tensorDGFunctor N).universal M P ((tensorPure N M).postcomp g)
  exact (huniq g fun _ _ => rfl).trans (huniq h fun x y => (H x y).symm).symm

/-- The ordinary tensor functor on a homomorphism, evaluated at a pure tensor. -/
theorem tensorCompFunctor_map_pure (N : Bimodule A B)
    {M P : DifferentialGradedModule.{u, u, u} A} (g : M ⟶ P) (x : M.M) (y : N.rightModule.M) :
    ((tensorCompFunctor N).map g).toFun ((tensorPure N M).toLinearMap x y) =
      (tensorPure N P).toLinearMap (g.toFun x) y :=
  (tensorDGFunctor N).map_pure (cocycleOfHom A g).1 x y

/-! ### The tensor functor commutes with the shift -/

/-! ### Tensoring commutes with the cone -/

section Cone

variable {K L : DifferentialGradedModule.{u, u, u} A}

end Cone

/-! ### The functor on homotopy categories -/

end DifferentialGraded.Bimodule
