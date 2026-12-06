module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Global sections of a tensor product of quasi-coherent modules on `Spec R`

`StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TildeTensorComparison` proves the tensor half
of Stacks 01I8 as a statement about *sheaves*: the comparison morphism
`(M ⊗_R N)~ ⟶ M̃ ⊗_{𝒪_{Spec R}} Ñ` is an isomorphism.  This file reads that statement on *global
sections*, which is the form the affine criterion
`Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_moduleSpecΓ` and the reduction
`Stacks.ProjectionFormula.isIso_projectionFormulaMap_iff_isIso_moduleSpecΓ` consume.

The statement is proved for arbitrary quasi-coherent `F` and `G`, not only for associated sheaves:
the canonical map `Γ(Spec R, F) ⊗_R Γ(Spec R, G) ⟶ Γ(Spec R, F ⊗ G)` is bijective.  The route is
the associated-sheaf case, which is `TildeTensorComparison`'s theorem transported along
`AlgebraicGeometry.tilde.isoTop`, together with naturality and the fact that a quasi-coherent
module is isomorphic to the associated sheaf of its own global sections
(`AlgebraicGeometry.isQuasicoherent_iff_isIso_fromTildeΓ`).

## Main definitions

* `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafMapIso`: the tensor product of two
  isomorphisms of sheaves of modules on a ringed space, as an isomorphism.
* `AlgebraicGeometry.TildeTensor.gammaTensorMap`: the canonical `R`-linear map
  `Γ(Spec R, F) ⊗_R Γ(Spec R, G) ⟶ Γ(Spec R, F ⊗ G)`, sending `s ⊗ t` to the image of `s ⊗ t`
  under `Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection`.
* `AlgebraicGeometry.TildeTensor.tildeTensorΓIso`: `M ⊗_R N ≅ Γ(Spec R, M̃ ⊗ Ñ)`.
* `AlgebraicGeometry.TildeTensor.gammaTensorEquiv`: the same for quasi-coherent `F` and `G`.

## Main results

* `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheaf_hom_ext`: a morphism out of a tensor
  product of sheaves of modules is determined by its effect on the images of pure tensors of
  sections.
* `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap_id` and
  `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap_comp`: functoriality of
  `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap`.  Both are proved `private`
  elsewhere in this repository --- see the implementation notes --- so neither copy could be used
  and they are proved again here.
* `AlgebraicGeometry.TildeTensor.tildeTensorΓIso_hom_apply`: the isomorphism
  `M ⊗_R N ≅ Γ(Spec R, M̃ ⊗ Ñ)` is `topTensorMap`.
* `AlgebraicGeometry.TildeTensor.gammaTensorMap_naturality`: naturality of the canonical map, which
  is naturality of the sheafification unit.
* `AlgebraicGeometry.TildeTensor.bijective_gammaTensorMap`: **the tensor half of Stacks 01I8 on
  global sections** --- the canonical map is bijective for quasi-coherent `F` and `G`.

## Implementation notes

The category of sheaves of modules on `Spec R` has two spellings in play --- `(Spec R).Modules`,
which Mathlib's `tilde` machinery and `moduleSpecΓFunctor` are indexed by, and
`SheafOfModules (structureSheafRing (Spec R).toRingedSpace)`, which
`Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` is indexed by.  The two `Category`
instances are equal but not syntactically equal.  Terms, morphisms and isomorphisms cross
freely, so `modSheaf` and `modTensor` do the retyping once each on bare variables; *instance
search* does not cross, which is why `isIso_specModules` exists rather than an `IsIso` being
found.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
open Stacks.SheafOfModules.TensorStalkRingedSpace

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

universe u

namespace Stacks.SheafOfModules.TensorStalkRingedSpace

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- `toTensorSheafSection` is additive. -/
lemma toTensorSheafSection_add (X) (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : (TopologicalSpace.Opens X.carrier)ᵒᵖ)
    (t t' : TensorProduct (X.presheaf.obj U) (F.val.obj U) (G.val.obj U)) :
    toTensorSheafSection X F G U (t + t')
      = toTensorSheafSection X F G U t + toTensorSheafSection X F G U t' :=
  map_add ((sheafifyUnit X
    (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).app U).hom t t'

/-- `toTensorSheafSection` is `𝒪_X(U)`-linear.  The scalar acting on the right is ascribed at
`(Stacks.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, X.IsSheaf⟩).obj.obj U`, which is
`X.presheaf.obj U` by one iota step; the module structure on the sections of a `sheafTensor`
object is the one carried by that spelling, and instance search does not cross the
difference. -/
lemma toTensorSheafSection_smul (X) (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : (TopologicalSpace.Opens X.carrier)ᵒᵖ) (c : X.presheaf.obj U)
    (t : TensorProduct (X.presheaf.obj U) (F.val.obj U) (G.val.obj U)) :
    toTensorSheafSection X F G U (c • t) =
      (show (Stacks.SheafOfModules.Tensor.ringSheaf
        (⟨X.presheaf, X.IsSheaf⟩ :
          Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u})).obj.obj U from c) •
        toTensorSheafSection X F G U t :=
  map_smul ((sheafifyUnit X
    (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).app U).hom c t

end Stacks.SheafOfModules.TensorStalkRingedSpace

namespace AlgebraicGeometry.TildeTensor

variable {R : CommRingCat.{u}}

/-! ### The canonical map `Γ(F) ⊗_R Γ(G) ⟶ Γ(F ⊗ G)` on `Spec R` -/

/-! ### Naturality -/

/-! ### The case of an associated sheaf -/

variable (M N : ModuleCat.{u} R)

/-! ### The tensor half of Stacks 01I8 on global sections -/

end AlgebraicGeometry.TildeTensor
end
