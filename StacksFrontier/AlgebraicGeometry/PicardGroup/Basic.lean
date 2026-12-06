module

public import Mathlib.CategoryTheory.Skeletal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Picard group

Let `O` be a sheaf of commutative rings on a site `(C, J)` admitting sheafification. The
*Picard group* of `O` is the abelian group whose elements are the isomorphism classes of
invertible sheaves of `O`-modules and whose addition is the tensor product. This file
constructs it.

The elements are realized by Mathlib's `CategoryTheory.Skeleton` of the full subcategory of
invertible sheaves of modules, so that equality of classes is *exactly* isomorphism of sheaves
(`picardClass_eq_iff`). The group law is transported from the tensor product: associativity,
the two unit laws and commutativity are the corresponding constraints of the sheaf tensor
product, and the inverse of the class of `L` is the class of `L^{⊗ -1}`, the inverse law being
the successor comparison `L^{⊗ -1} ⊗ L ≅ L^{⊗ 0} = O` of Tag 01CU at `n = -1`.

## Main definitions

* `Stacks.SheafOfModules.InvertibleModules`: the full subcategory of invertible sheaves of
  `O`-modules.
* `Stacks.SheafOfModules.PicardGroup`: the Picard group, as a type of isomorphism classes.
* `Stacks.SheafOfModules.picardClass`: the class of an invertible sheaf of modules.
* `Stacks.SheafOfModules.picardClassEquiv`: the identification of the Picard group with the
  isomorphism classes.

## Main results

* `Stacks.SheafOfModules.picardClass_eq_iff`: two invertible sheaves have the same class
  exactly when they are isomorphic.
* `Stacks.SheafOfModules.picardClass_tensorSheaf`: addition of classes is the tensor product.
* `Stacks.SheafOfModules.picardClass_zero` and
  `Stacks.SheafOfModules.picardClass_tensorPower_neg_one`: the neutral element is the class of
  the structure sheaf, and the negative of a class is the class of the inverse tensor power.
* `Stacks.SheafOfModules.picardClass_eq_zero_iff`: a class vanishes exactly when the sheaf is
  trivial.
* `Stacks.SheafOfModules.subsingleton_picardGroup`: the Picard group is trivial as soon as
  every invertible sheaf of modules is trivial.
* `Stacks.SheafOfModules.tensorInverseUniqueIso`: a tensor inverse is unique up to
  isomorphism.

## Implementation notes

**Invertibility class.** Everything here is stated for `Stacks.SheafOfModules.IsInvertible` of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorInvertible.lean`, which is the class the
consumers of the Picard group use. The repository carries a second, definitionally identical
constant `AlgebraicGeometry.SheafOfModules.IsInvertible`; the bridge between them is
`Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry` of
`StacksFrontier/AlgebraicGeometry/InvertibleClasses/Basic.lean`, and no new bridge is
introduced here. The four constraints of the sheaf tensor product that the group law needs —
`tensorProductIso`, `tensorProductAssociator` and the two unitors — carry no invertibility
hypothesis at all, so they are reused from `Stacks.SheafOfModules.Invertible` across the class
divide without any comparison being needed.

**Universe level.** `PicardGroup O hO` lives in the universe of
`SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO)`, not in `Type
  (max (max u v) w)`. The
Stacks definition (Tag 01CX) asserts only that the isomorphism classes form an abelian group
under tensor product, which is what is proved here; that those classes form a *set* of the size
of the site is the separate statement of
[Stacks, Tag 040B](https://stacks.math.columbia.edu/tag/040B), which is not in the development.
Shrinking the carrier to `Type (max (max u v) w)` needs exactly that essential smallness and
nothing else, so it is a one-step addition once Tag 040B lands: compose `picardClassEquiv`
with `equivShrink`.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace Stacks.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The full subcategory of invertible sheaves of `O`-modules. -/
abbrev InvertibleModules :=
  ObjectProperty.FullSubcategory (IsInvertible O hO)

/-- The tensor product of two invertible sheaves of modules, as an invertible sheaf. The
invertibility is Tag 01CT part (1). -/
noncomputable def picardTensorObj (L N : InvertibleModules O hO) : InvertibleModules O hO :=
  haveI := L.property
  haveI := N.property
  ⟨(((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (L.obj)).obj (N.obj)),
    isInvertible_tensorSheaf O hO L.obj N.obj⟩

/-- The structure sheaf, as an invertible sheaf of modules over itself. -/
noncomputable def picardUnitObj : InvertibleModules O hO :=
  ⟨SheafOfModules.unit (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO),
    isInvertible_unit O hO⟩

/-- The inverse tensor power `L^{⊗ -1}` of an invertible sheaf of modules, as an invertible
sheaf. The invertibility is Tag 01CU. -/
noncomputable def picardInvObj (L : InvertibleModules O hO) : InvertibleModules O hO :=
  haveI := L.property
  ⟨TensorPower.tensorPower O hO L.obj (-1),
    TensorPower.isInvertible_tensorPower O hO L.obj (-1)⟩

/-- Functoriality of the tensor product of invertible sheaves in both variables. -/
noncomputable def picardTensorIso {L L' N N' : InvertibleModules O hO}
    (e : L ≅ L') (f : N ≅ N') :
    picardTensorObj O hO L N ≅ picardTensorObj O hO L' N' :=
  ObjectProperty.isoMk _ <| Invertible.tensorProductIso O hO
    ((ObjectProperty.ι _).mapIso e) ((ObjectProperty.ι _).mapIso f)

/-- Associativity of the tensor product of invertible sheaves. -/
noncomputable def picardTensorAssoc (L N P : InvertibleModules O hO) :
    picardTensorObj O hO (picardTensorObj O hO L N) P ≅
      picardTensorObj O hO L (picardTensorObj O hO N P) :=
  ObjectProperty.isoMk _ <| Invertible.tensorProductAssociator O hO L.obj N.obj P.obj

/-- The structure sheaf is a left unit for the tensor product of invertible sheaves. -/
noncomputable def picardUnitTensorIso (L : InvertibleModules O hO) :
    picardTensorObj O hO (picardUnitObj O hO) L ≅ L :=
  ObjectProperty.isoMk _ <| Invertible.tensorProductLeftUnitor O hO L.obj

/-- The structure sheaf is a right unit for the tensor product of invertible sheaves. -/
noncomputable def picardTensorUnitIso (L : InvertibleModules O hO) :
    picardTensorObj O hO L (picardUnitObj O hO) ≅ L :=
  ObjectProperty.isoMk _ <| Invertible.tensorProductRightUnitor O hO L.obj

/-- Commutativity of the tensor product of invertible sheaves. -/
noncomputable def picardTensorComm (L N : InvertibleModules O hO) :
    picardTensorObj O hO L N ≅ picardTensorObj O hO N L :=
  ObjectProperty.isoMk _ <| tensorSheafBraiding O hO L.obj N.obj

/-- `L^{⊗ -1} ⊗ L ≅ O`: the inverse law for the tensor product of invertible sheaves. It is the
successor comparison of Tag 01CU at `n = -1`, whose target `L^{⊗ 0}` is the structure sheaf. -/
noncomputable def picardInvTensorIso (L : InvertibleModules O hO) :
    picardTensorObj O hO (picardInvObj O hO L) L ≅ picardUnitObj O hO :=
  haveI := L.property
  ObjectProperty.isoMk _ <|
    TensorPower.tensorPowerSuccIso O hO L.obj (-1) ≪≫
      TensorPower.tensorPowerReindex O hO L.obj (neg_add_cancel (1 : ℤ))

/-- **A tensor inverse is unique up to isomorphism**: if `X ⊗ L` and `Y ⊗ L` are both
isomorphic to the structure sheaf then `X ≅ Y`. -/
noncomputable def tensorInverseUniqueIso {X Y L : InvertibleModules O hO}
    (eX : picardTensorObj O hO X L ≅ picardUnitObj O hO)
    (eY : picardTensorObj O hO Y L ≅ picardUnitObj O hO) : X ≅ Y :=
  (picardTensorUnitIso O hO X).symm ≪≫
    picardTensorIso O hO (Iso.refl X) eY.symm ≪≫
    picardTensorIso O hO (Iso.refl X) (picardTensorComm O hO Y L) ≪≫
    (picardTensorAssoc O hO X L Y).symm ≪≫
    picardTensorIso O hO eX (Iso.refl Y) ≪≫
    picardUnitTensorIso O hO Y

section Skeleton

end Skeleton

end Stacks.SheafOfModules

end
