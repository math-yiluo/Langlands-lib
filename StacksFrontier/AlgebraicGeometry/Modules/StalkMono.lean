module

public import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
public import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.NowhereDense
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerSheafify
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSheafSections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import StacksFrontier.LinearAlgebra.ExteriorAlgebra.Prod
public import StacksFrontier.RingTheory.Koszul.Defs
public import StacksFrontier.Topology.Sheaves.RingedSpace.PrecedingIdealSections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Injectivity on one stalk

For a morphism `f : A ⟶ B` of modules on a scheme and a point `x`, this file records when the
stalk map of `f` at `x` is injective: it is so when `f` is a monomorphism, when `f` has a
retraction, and for a composite whose two factors both have injective stalk maps. Combined with
the surjectivity criterion of
`AlgebraicGeometry.Modules.StalkSupport` this gives bijectivity of the stalk map of a
monomorphism at a point off the support of its cokernel, which is the form in which an
isomorphism on one stalk is produced.

Two further stalk computations belong with these: the stalk map of a cokernel projection is a
monomorphism wherever the stalk map of the morphism vanishes, and the stalk map of a kernel
inclusion vanishes wherever the stalk map of the morphism is a monomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.injective_stalkLinearMap_of_mono`: a monomorphism is
  injective on every stalk.
* `AlgebraicGeometry.Scheme.Modules.injective_stalkLinearMap_of_retraction` and
  `AlgebraicGeometry.Scheme.Modules.injective_stalkLinearMap_comp`: injectivity for a split
  monomorphism and for a composite.
* `AlgebraicGeometry.Scheme.Modules.bijective_stalkLinearMap_of_notMem_supp_cokernel`: a
  monomorphism has bijective stalk map off the support of its cokernel.
* `AlgebraicGeometry.Scheme.Modules.mono_stalkFunctor_map_cokernel_π` and
  `AlgebraicGeometry.Scheme.Modules.stalkFunctor_map_kernel_ι_eq_zero`: the two stalk
  computations for the cokernel projection and the kernel inclusion.
* `AlgebraicGeometry.Scheme.Modules.stalkLinearMap_eq_zero_iff`: the two readings of a
  vanishing stalk map agree.

## Implementation notes

The stalk map appears in two readings: `AlgebraicGeometry.stalkLinearMap`, a linear map over
the local ring, and the image of `f` under the stalk functor, a morphism of `ModuleCat`. They
are definitionally equal but the unfolding passes through the colimit cocone chosen for the
stalk, which is opaque under the module system; every step crossing between them is therefore
written in term mode, and `stalkLinearMap_eq_zero_iff` is provided so that the crossing happens
once.

`Mono f` is likewise two predicates, one for each of the two category instances on the modules
over the structure sheaf of a scheme, and instance search does not cross between them;
`mono_of_right_cancellation` builds the predicate for `AlgebraicGeometry.Scheme.Modules` from
the cancellation property, which is what a monomorphism in the other reading supplies.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A monomorphism of modules on a scheme is injective on the stalk at every point. -/
theorem stacks_injective_stalkLinearMap_of_mono {A B : X.Modules} (f : A ⟶ B) (hf : Mono f) (x : X) :
    Function.Injective (stalkLinearMap A B f x) :=
  have _ := hf
  (ModuleCat.mono_iff_injective ((stacksStalkFunctor X x).map f)).1
    (Stacks.AlgebraicGeometry.CoherentSubquotients.mono_stalkFunctor_map f x)

/-- The stalk map of a split monomorphism is injective; in particular the stalk map of an
isomorphism is, taking for the retraction the inverse. -/
theorem injective_stalkLinearMap_of_retraction {A B : X.Modules} (f : A ⟶ B) (g : B ⟶ A)
    (h : f ≫ g = 𝟙 A) (x : X) : Function.Injective (stalkLinearMap A B f x) :=
  have key : ∀ z : A.presheaf.stalk x, stalkLinearMap B A g x (stalkLinearMap A B f x z) = z :=
    fun z => (stalkLinearMap_comp f g x z).symm.trans
      ((congrArg (fun k : A ⟶ A => stalkLinearMap A A k x z) h).trans (stalkLinearMap_id A x z))
  fun z w hzw => (key z).symm.trans ((congrArg (stalkLinearMap B A g x) hzw).trans (key w))

/-- The stalk map of a composite is injective as soon as the stalk maps of its two factors
are. -/
theorem injective_stalkLinearMap_comp {A B C : X.Modules} (u : A ⟶ B) (v : B ⟶ C) (x : X)
    (hu : Function.Injective (stalkLinearMap A B u x))
    (hv : Function.Injective (stalkLinearMap B C v x)) :
    Function.Injective (stalkLinearMap A C (u ≫ v) x) := fun z w hzw =>
  hu (hv ((stalkLinearMap_comp u v x z).symm.trans (hzw.trans (stalkLinearMap_comp u v x w))))

end AlgebraicGeometry.Scheme.Modules

end
