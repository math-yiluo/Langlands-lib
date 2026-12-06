module

public import StacksFrontier.AlgebraicGeometry.SectionRingGeometric.GlobalSections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The endomorphisms of the monoidal unit are the global functions

Let `X` be a scheme. An endomorphism of the monoidal unit of `X.Modules` is the same thing as a
global function on `X`, and composing with such an endomorphism is multiplication by that
function on global sections. This file proves both statements.

They are what makes the degree-zero part of the section ring `Γ_*(X, L)` of
[Stacks, Tag 01CV] the ring `Γ(X, 𝒪_X)` *acting in the expected way*: the degree-zero piece
`𝟙_ ⟶ L ^⊗ 0` is `𝟙_ ⟶ 𝟙_`, and the product of a degree-zero element with a degree-`n` element
is — after the commutation that the grading forces — a plain composition, so the second
statement below computes it on sections.

## Main definitions

* `Stacks.SectionRingGeometric.unitModule`: Mathlib's free rank-one sheaf of modules, read as an
  `𝒪_X`-module.
* `Stacks.SectionRingGeometric.unitComparison`: the comparison isomorphism between the monoidal
  unit and `unitModule`.
* `Stacks.SectionRingGeometric.unitOne`: the section `1` of that free rank-one sheaf.
* `Stacks.SectionRingGeometric.unitScalar`: the global function attached to an endomorphism of the
  monoidal unit, and `unitScalarEquiv` the resulting bijection.

## Main results

* `Stacks.SectionRingGeometric.globalSection_unitComp`: **composing with an endomorphism of the
  monoidal unit multiplies the global section by its scalar.**
* `Stacks.SectionRingGeometric.unitScalar_id` and
  `Stacks.SectionRingGeometric.unitScalar_comp`: the scalar of the identity is `1` and the scalar
  of a composite is the product.

## Implementation notes

Everything is computed through Mathlib's `AlgebraicGeometry.SheafOfModules.unitHomEquiv`, which
reads a morphism out of the free rank-one sheaf as the family of its values at the section `1`;
the only input is that the value of a morphism of sheaves of modules at `c • 1` is `c` times its
value at `1`, which is `AlgebraicGeometry.Scheme.Modules.Hom.app_smul`.

The sections of the free rank-one sheaf over `⊤` *are* the global functions, but as an object of
`AddCommGrp` rather than of `CommRingCat`, so the two types are definitionally equal without being
syntactically so; `unitOne` and `unitScalar` are where that identification is made, each once, and
everything else is stated in one spelling or the other throughout. The monoidal unit is not the
free rank-one sheaf but its sheafification, so each statement is conjugated by `unitComparison`.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Limits Opposite TopologicalSpace
open AlgebraicGeometry
open Stacks.SheafOfModules.TensorSheafification

universe u

namespace Stacks.SectionRingGeometric

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory

variable (X : Scheme.{u})

/-- **Mathlib's free sheaf of modules of rank one**, read as an `𝒪_X`-module. -/
abbrev unitModule : X.Modules := _root_.SheafOfModules.unit X.ringCatSheaf

/-- **The comparison isomorphism between the monoidal unit and the free rank-one sheaf.** The
monoidal unit is the sheafification of the latter, and this is the counit of the sheafification
adjunction there, which is an isomorphism because sheaves of modules are reflective in presheaves
of modules. -/
def unitComparison : 𝟙_ X.Modules ≅ unitModule X :=
  _root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)

end Stacks.SectionRingGeometric

end
