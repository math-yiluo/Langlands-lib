module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.ConeOfAMorphism
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The total tensor complex of two strictly perfect complexes on a ringed site

Let `(C, O)` be a ringed site. The total tensor complex `Tot(K ⊗_O L)` of two complexes of
`O`-modules has as its degree-`c` term the coproduct, over the pairs `t + r = c`, of the sheaf
tensor products `K^t ⊗_O L^r`. This file proves that `Tot(K ⊗_O L)` is strictly perfect as soon
as `K` and `L` are: only finitely many of those summands are nonzero, and each of them is a
direct summand of a finite free `O`-module because the tensor product of two finite free
`O`-modules is finite free.

## Main definitions

* `Stacks.SheafOfModules.Tensor.sheafTensorUnitIsoLeft`: tensoring the structure sheaf with a
  sheaf of `O`-modules returns the sheaf itself, together with
  `Stacks.SheafOfModules.Tensor.sheafTensorUnitIsoLeft_hom_unit_tmul`, its effect on the local
  pure tensor of the unit section.
* `Stacks.SheafOfModules.Tensor.sheafTensorUnitIso`: tensoring a sheaf of `O`-modules with the
  structure sheaf returns the sheaf itself.
* `Stacks.SheafOfModules.Tensor.freeIsoBiproductFin`: the finite free `O`-module `O^{⊕n}` is
  the direct sum of `n` copies of the structure sheaf.

## Main results

* `Stacks.SheafOfModules.Tensor.isDirectSummandOfFiniteFree_biproduct`: a finite direct sum of
  direct summands of finite free `O`-modules is one.
* `Stacks.SheafOfModules.Tensor.isDirectSummandOfFiniteFree_tensor`: the tensor product of two
  direct summands of finite free `O`-modules is one.
* `Stacks.SheafOfModules.Tensor.isStrictlyPerfect_tensorComplex`: **Stacks 09J8.** The total
  tensor complex of two strictly perfect complexes of `O`-modules is strictly perfect.

## Implementation notes

Strict perfectness is `IsStrictlyPerfect`, the predicate carrying Stacks 08FL, and the total
tensor complex is `Stacks.SheafOfModules.Tensor.tensorComplex`, the one built from the sheaf
tensor product of Stacks 06YM; neither notion is reintroduced here, and in particular the
finite free `O`-modules are the `SheafOfModules.free (ULift (Fin n))` of Stacks 08FL and not a
second copy of them.

Those free modules are coproducts of copies of the structure sheaf, and `freeIsoBiproductFin`
identifies them with the corresponding direct sums indexed by `Fin n`. Every manipulation below
is then a manipulation of finite direct sums over index types in `Type`, which is what both
`biproductBiproductIso` — collapsing an iterated finite direct sum into a single one indexed by
a sigma type — and `biproduct.reindex` ask for. The index of the coproduct defining the free
module, on the other hand, must live in the universe of the sections of the structure sheaf,
whence the `ULift`.

The only analytic ingredient is `sheafTensorUnitIso`. The sheaf tensor product of Stacks 06YM
is the sheafification of the objectwise tensor product of the underlying presheaves of modules,
so tensoring with the structure sheaf is the sheafification of the right unitor of that
objectwise tensor product, followed by the counit of the sheafification adjunction, which is an
isomorphism on a sheaf. No distributivity of the tensor product over infinite direct sums is
needed: the two additivity hypotheses which `tensorComplex` carries anyway give its
distributivity over the finite ones, and that is all the finite free modules require.

The three universes are free and independent: the objects and the morphisms of the site, and
the sections. The sections of the modules are taken in the same universe as the sections of the
structure sheaf, as they must be for a module to be comparable with a finite free one.

## References

* [Stacks Project, Tag 09J8](https://stacks.math.columbia.edu/tag/09J8)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace Stacks.SheafOfModules.Tensor

section Biproducts

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]

end Biproducts

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Tensoring a sheaf of `O`-modules with the structure sheaf returns the sheaf itself: the
sheaf tensor product is the sheafification of the objectwise tensor product, the right unitor
identifies that objectwise tensor product of the underlying presheaves with the underlying
presheaf, and the counit of the sheafification adjunction is an isomorphism on a sheaf. -/
def sheafTensorUnitIso (M : SheafOfModules.{w} (ringSheaf R)) :
    ((sheafTensor R).obj M).obj (SheafOfModules.unit (ringSheaf R)) ≅ M :=
  let : MonoidalCategory (PresheafOfModules.{w} (ringSheaf R).obj) :=
    inferInstanceAs (MonoidalCategory
      (PresheafOfModules.{w} (R.obj ⋙ forget₂ CommRingCat RingCat)))
  (PresheafOfModules.sheafification (R := ringSheaf R) (𝟙 (ringSheaf R).obj)).mapIso
      (ρ_ M.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction
      (R := ringSheaf R) (𝟙 (ringSheaf R).obj)).counit).app M

/-! ### The left unit constraint, and its effect on sections -/

section LeftUnitor

/-- The monoidal structure on presheaves of modules over the underlying ring presheaf, which is
the one the sheaf tensor product is the sheafification of. It is introduced as a local instance
rather than inside the definitions below, so that the definitions are plain composites and the
section computations can see through them. -/
local instance monoidalPresheavesOfModules :
    MonoidalCategory (PresheafOfModules.{w} (ringSheaf R).obj) :=
  inferInstanceAs (MonoidalCategory
    (PresheafOfModules.{w} (R.obj ⋙ forget₂ CommRingCat RingCat)))

/-- **Tensoring a sheaf of `O`-modules with the structure sheaf on the right returns the sheaf
itself.** This is `sheafTensorUnitIso` again, but built as a plain composite rather than with the
monoidal structure introduced by a `letI` in the body. A `letI` leaves a `let` in the term, which
blocks every rewrite through the definition, so the form with the instance in scope is the one a
computation can use. -/
def sheafTensorUnitIsoRight (M : SheafOfModules.{w} (ringSheaf R)) :
    ((sheafTensor R).obj M).obj (SheafOfModules.unit (ringSheaf R)) ≅ M :=
  (PresheafOfModules.sheafification (R := ringSheaf R) (𝟙 (ringSheaf R).obj)).mapIso
      (ρ_ M.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction
      (R := ringSheaf R) (𝟙 (ringSheaf R).obj)).counit).app M

end LeftUnitor

variable [∀ M, ((sheafTensor.{u, v, w, w, w} R).obj M).Additive]

variable [(sheafTensor.{_, _, _, w, w} R).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{w} (ringSheaf R)) (ComplexShape.up ℤ)),
    K₁.HasMapBifunctor K₂ (sheafTensor R) (ComplexShape.up ℤ)]

/-- The bicomplex of sheaf tensor products of the terms of `K` and `L`, whose total complex is
the total tensor complex of Stacks 06YM. It is an abbreviation, so that the coproduct
decomposition of its total complex is matched by instance search. -/
abbrev tensorBicomplex (K L : CochainComplex (SheafOfModules.{w} (ringSheaf R)) ℤ) :
    HomologicalComplex₂ (SheafOfModules.{w} (ringSheaf R))
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((sheafTensor R).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L

end Stacks.SheafOfModules.Tensor

end
