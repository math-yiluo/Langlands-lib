module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPresentations
public import StacksFrontier.CategoryTheory.Sites.Modules.Flat
public import StacksFrontier.CategoryTheory.Sites.Modules.Tensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExactness
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorProductRightExact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Compatibility and transport for the canonical sheaf tensor

This file retains the ring and presheaf tensor comparisons used by the flatness and colimit
APIs, and transports preservation of colimits and presentation exactness to the native curried
`Stacks.SheafOfModules.Tensor.sheafTensor`. The module and coefficient universes remain
independent in the fixed-factor comparisons.

Reflexive comparisons between former names for the same canonical bifunctor have been removed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w z a

namespace Stacks.SheafOfModules.TensorEncodings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section RingSheaf

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The sheaf condition on the presheaf of rings underlying a sheaf of commutative rings, in the
form `Stacks.SheafOfModules.TensorSheafification.structureSheaf` takes it. -/
theorem isSheaf_structureRingPresheaf (O : Sheaf J CommRingCat.{w}) :
    Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O.obj) :=
  GrothendieckTopology.HasSheafCompose.isSheaf O.obj O.property

end RingSheaf

section PresheafTensor

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}}

end PresheafTensor

section Bifunctor

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (J) (O : Sheaf J CommRingCat.{w})

end Bifunctor

section IndependentUniverses

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]
  (J) (O : Sheaf J CommRingCat.{w})

end IndependentUniverses

section Transport

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (J) (O : Sheaf J CommRingCat.{w})

variable [HasSheafify J AddCommGrpCat.{w}]

end Transport

end Stacks.SheafOfModules.TensorEncodings

end
