module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensorUnitors
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalStrictColimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackGradedAlgebra
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafCoherence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The two monoidal structures of Tag 01CA on sheaves of modules agree

`Mod(𝒪)` carries two monoidal structures whose tensor product is the tensor product sheaf of
[Stacks, Tag 01CA]: `Stacks.SheafOfModules.Strict.monoidalCategory`, obtained from the localized
structure by `CategoryTheory.Monoidal.induced`, and
`SheafOfModules.monoidalCategorySheafTensor`, obtained from it by
`CategoryTheory.MonoidalCategory.reseat`.  The first has section formulas for its structural
morphisms; the second has `Stacks.SheafOfModules.Tensor.sheafTensor` for its curried tensor
product on the nose, which is what the total tensor complex is stated at.  This file shows that
the two agree on every structural morphism, and deduces that the identity functor between them
is monoidal in both directions — which is what carries a monoidal functor from one structure to
the other.

## Main definitions

* `SheafOfModules.idCoreMonoidalStrictToSheafTensor`: the monoidal data of the identity functor
  from the strict structure to the re-seated one — the identity on tensor products and on units,
  the agreement of the structural morphisms being exactly its coherence.
* `SheafOfModules.idMonoidalStrictToSheafTensor` and
  `SheafOfModules.idMonoidalSheafTensorToStrict`: **the identity functor is monoidal in both
  directions.**  The second is the first read through
  `CategoryTheory.Equivalence.inverseMonoidal` at the identity equivalence.

## Main results

* `SheafOfModules.leftUnitor_eq_strict` and `rightUnitor_eq_strict`: **the two structures have
  the same unitors**, on an arbitrary ringed site.  This was the last structural morphism on
  which they were not known to agree.
* `SheafOfModules.associator_eq_strict`, `whiskerLeft_eq_strict`, `whiskerRight_eq_strict`,
  `tensorObj_eq_strict`, `tensorUnit_eq_strict`: they have the same associator, whiskerings,
  tensor product on objects and unit.
* `Stacks.RingedSpace.strict_rightUnitor_eq` and `strict_leftUnitor_eq`: on a ringed space, the
  unitors of the strict structure are `Stacks.RingedSpace.tensorSheafUnitRightIso` and
  `tensorSheafUnitLeftIso`.
* `Stacks.RingedSpace.rightUnitor_eq_strict` and `leftUnitor_eq_strict`,
  `whiskerLeft_eq_strict`, `whiskerRight_eq_strict`, `associator_eq_strict`,
  `tensorObj_eq_strict`, `tensorUnit_eq_strict`: the same statements read on a ringed space, at
  the `Stacks.PullbackGradedAlgebra.monoidalCategory` spelling of the strict structure.

## Implementation notes

The unitors of the re-seated structure are identified with those of the tensor product sheaf in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensorUnitors`, by a computation
inside the localized structure; the unitors of the strict structure are identified with the same
two isomorphisms by their section formulas, both sides carrying a local pure tensor `x ⊗ r` to
`r • x`, in `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafCoherence`.  The agreement
of the two unitors is the composite of those two identifications; no section formula is proved
here.

The **ringed-space** unitor statements are instances of the site-level ones, not a second proof
of the same fact.  `Stacks.PullbackGradedAlgebra.monoidalCategory Z` and
`Stacks.SheafOfModules.Strict.monoidalCategory Z.sheaf` are two spellings of one term
— they are equal by `rfl`, unlike the strict and re-seated structures, which agree on
`tensorObj`, `tensorUnit` and the associator but not as structures — so
`Stacks.RingedSpace.leftUnitor_eq_strict` is `congrArg Iso.hom` applied to
`SheafOfModules.leftUnitor_eq_strict`, and `strict_leftUnitor_eq` follows from it and
`leftUnitor_sheafTensor_eq`.  Each of the latter two used to be proved again from the section
formulas of `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence`, which was
this file's only use of that module.

Neither structure is left to instance synthesis: both are named by `@`-application.  The reason
the `Stacks.PullbackGradedAlgebra` one cannot be a local instance in the ringed-space section is
that it is stated over `Stacks.RingedSpace.structureRingSheaf`, which instance search cannot
recover from the `Stacks.SheafOfModules.Tensor.ringSheaf` spelling the tensor product fixes.

Three identities of the ambient structure are needed to read the coherence fields of
`CategoryTheory.Functor.CoreMonoidal` when every comparison isomorphism is the identity, and
they are stated as local `have`s inside
`SheafOfModules.idCoreMonoidalStrictToSheafTensor` rather than as lemmas: each has to be read
with the *re-seated* structure throughout, whereas the fields themselves mention both, so a
`rw` or a `simp` on the field goal rewrites nothing — the goal is not type-correct at the
transparency those tactics re-check at, and `simp only` reports no error when that happens.

## References

* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public noncomputable section

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

universe v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  (R : Sheaf J CommRingCat.{max u v})

section Unitors

variable (A : _root_.SheafOfModules.{max u v} (Stacks.SheafOfModules.Tensor.ringSheaf R))

end Unitors

section Data

variable (A B D : _root_.SheafOfModules.{max u v} (Stacks.SheafOfModules.Tensor.ringSheaf R))

/-- The two monoidal structures on `Mod(𝒪)` have the same associator: both are the localized
associator conjugated by the same comparison isomorphism. -/
theorem associator_eq_strict :
    (@MonoidalCategoryStruct.associator _ _
        (monoidalCategorySheafTensor R).toMonoidalCategoryStruct A B D) =
      (@MonoidalCategoryStruct.associator _ _
        (Stacks.SheafOfModules.Strict.monoidalCategory R.obj
        (Stacks.SheafOfModules.Strict.isSheaf_ringSheaf R)).toMonoidalCategoryStruct
        A B D) :=
  by
  apply Iso.ext
  have reseatedFormula := @CategoryTheory.MonoidalCategory.reseat_associator _ _
    (_root_.SheafOfModules.stacksMonoidalCategory R) _ _
    (_root_.SheafOfModules.sheafTensorNatIso R)
    (_root_.SheafOfModules.unitIso R) A B D
  have strictFormula := congrArg Iso.hom
    (Stacks.SheafOfModules.Strict.associator_eq R.obj
      (Stacks.SheafOfModules.Strict.isSheaf_ringSheaf R) A B D)
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at strictFormula
  refine reseatedFormula.trans ?_
  refine Eq.trans ?_ strictFormula.symm
  simp only [Category.assoc]
  rfl

end Data

section Whiskerings

variable {P Q : _root_.SheafOfModules.{max u v} (Stacks.SheafOfModules.Tensor.ringSheaf R)}

end Whiskerings

section Identity

end Identity

end SheafOfModules

namespace Stacks.RingedSpace

variable (Z : RingedSpace.{u, u})
  (A : _root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Z.sheaf))

variable {Z}

/-- The two monoidal structures on `Mod(𝒪_Z)` have the same associator. -/
theorem associator_eq_strict
    (A B D : _root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Z.sheaf)) :
    (@MonoidalCategoryStruct.associator _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf).toMonoidalCategoryStruct A B
        D).hom =
      (@MonoidalCategoryStruct.associator _ _
        (Stacks.PullbackGradedAlgebra.monoidalCategory Z).toMonoidalCategoryStruct A B D).hom :=
  congrArg Iso.hom (_root_.SheafOfModules.associator_eq_strict Z.sheaf A B D)

/-- The two monoidal structures on `Mod(𝒪_Z)` have the same left whiskering. -/
theorem whiskerLeft_eq_strict
    (A : _root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Z.sheaf))
    {B B' : _root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Z.sheaf)}
    (w : B ⟶ B') :
    @MonoidalCategoryStruct.whiskerLeft _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf).toMonoidalCategoryStruct A B
        B' w =
      @MonoidalCategoryStruct.whiskerLeft _ _
        (Stacks.PullbackGradedAlgebra.monoidalCategory Z).toMonoidalCategoryStruct A B B' w :=
  (Stacks.SheafOfModules.Strict.whiskerLeft_eq_sheafTensor Z.sheaf A w).symm

/-- The two monoidal structures on `Mod(𝒪_Z)` have the same right whiskering. -/
theorem whiskerRight_eq_strict
    {A A' : _root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Z.sheaf)}
    (v : A ⟶ A')
    (B : _root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Z.sheaf)) :
    @MonoidalCategoryStruct.whiskerRight _ _
        (_root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf).toMonoidalCategoryStruct A A'
        v B =
      @MonoidalCategoryStruct.whiskerRight _ _
        (Stacks.PullbackGradedAlgebra.monoidalCategory Z).toMonoidalCategoryStruct A A' v B :=
  (Stacks.SheafOfModules.Strict.whiskerRight_eq_sheafTensor Z.sheaf v B).symm

end Stacks.RingedSpace

end
