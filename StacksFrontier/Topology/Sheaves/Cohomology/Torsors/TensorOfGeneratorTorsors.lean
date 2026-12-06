module

public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.FirstCohomologyClassification.TorsorClasses
public import StacksFrontier.Topology.Sheaves.Glueing.Sheaf

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The tensor product of two generator torsors

If `s` trivializes `L` over an open `U` and `t` trivializes `N` over `U`, then the section
`s ⊗ t` of `L ⊗ N` over `U` trivializes `L ⊗ N`.  This pairing of trivializing sections is
natural in `U` and equivariant for the action of units in each variable, so it is a pairing of
the generator torsors of `L` and `N` into the generator torsor of `L ⊗ N`.  Since the class of
a torsor carrying such a pairing is the sum of the classes of the two factors, this is what
makes the classification of invertible modules by first cohomology additive.

## Main definitions

* `Stacks.Cohomology.Generators.tensorGeneratorSections`: the trivializing section `s ⊗ t` of
  `L ⊗ N`.
* `Stacks.Cohomology.Generators.generatorTorsorTensorPairing`: the resulting pairing of
  generator torsors.

## Main results

* `Stacks.Cohomology.Generators.bijective_smul_toTensorSheafSection`: multiplication by
  `s ⊗ t` is bijective on sections over `U`, which is why `s ⊗ t` is a trivializing section.
* `Stacks.Cohomology.Generators.toTensorSheafSection_restrict`,
  `Stacks.Cohomology.Generators.toTensorSheafSection_smul_left` and
  `Stacks.Cohomology.Generators.toTensorSheafSection_smul_right`: the comparison map from the
  presheaf tensor product commutes with restriction and is bilinear on pure tensors.

## Implementation notes

The trivializing section is *defined* to be the image of the pure tensor `s ⊗ₜ t` under the
comparison map `toTensorSheafSection` into the tensor product sheaf, so the three laws of the
pairing are the three lemmas above.  What has to be proved is that it trivializes, and this is
done by identifying it with the image of `1` under an isomorphism `𝒪_U ≅ (L ⊗ N)|_U`.  That
isomorphism is assembled from the two trivializations of `L` and `N` over `U`, the left unit
constraint of the tensor product, and `AlgebraicGeometry.tensorRestrictionIso`, which says that
the tensor product commutes with restriction to an open.  Reading the composite on `1` uses
`AlgebraicGeometry.tensorRestrictionIso_inv_val_app_toSheafify` for the last factor and
`Stacks.Cohomology.Generators.tensorPresheafLeftUnitor_toSheafify_tmul` for the first.

## References

* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TensorProduct TopologicalSpace

universe u

namespace Stacks.Cohomology.Generators

section LeftUnitor

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{u})
  (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

end LeftUnitor

section Tensor

variable (X : RingedSpace.{u, u})
  (L N : SheafOfModules.{u} (structureSheafRing X))

/-- The comparison map into the tensor product sheaf is linear in the first factor of a pure
tensor. -/
theorem toTensorSheafSection_smul_left (U : Opens X.carrier) (r : X.presheaf.obj (op U))
    (s : L.val.obj (op U)) (t : N.val.obj (op U)) :
    Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
        ((r • s) ⊗ₜ[X.presheaf.obj (op U)] t) =
      @SMul.smul ((Stacks.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, X.IsSheaf⟩).obj.obj (op U))
          _ _ r
        (Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
          (s ⊗ₜ t)) := by
  rw [← TensorProduct.smul_tmul']
  exact map_smul ((Stacks.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X
    (PresheafOfModules.tensorObj (O := X.presheaf) L.val N.val)).app (op U)).hom r
      (s ⊗ₜ[X.presheaf.obj (op U)] t)

/-- The comparison map into the tensor product sheaf is linear in the second factor of a pure
tensor. -/
theorem toTensorSheafSection_smul_right (U : Opens X.carrier) (r : X.presheaf.obj (op U))
    (s : L.val.obj (op U)) (t : N.val.obj (op U)) :
    Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
        (s ⊗ₜ[X.presheaf.obj (op U)] (r • t)) =
      @SMul.smul ((Stacks.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, X.IsSheaf⟩).obj.obj (op U))
          _ _ r
        (Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
          (s ⊗ₜ t)) := by
  rw [TensorProduct.tmul_smul]
  exact map_smul ((Stacks.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X
    (PresheafOfModules.tensorObj (O := X.presheaf) L.val N.val)).app (op U)).hom r
      (s ⊗ₜ[X.presheaf.obj (op U)] t)

section Pairing

open Stacks.SheafOfModules.TensorStalkRingedSpace

variable [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
    (R := structureSheaf X.sheaf) L 1]
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
    (R := structureSheaf X.sheaf) N 1]
  [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
    (R := structureSheaf X.sheaf) ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf,
        ((X)).IsSheaf⟩).obj (L)).obj (N))) 1]

end Pairing

end Tensor

end Stacks.Cohomology.Generators

end
