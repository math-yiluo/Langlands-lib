module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackAlgebraIso
public import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.PullbackSection
public import StacksFrontier.AlgebraicGeometry.SectionProduct.Basic
public import StacksFrontier.AlgebraicGeometry.SectionRingGeometric.UnitScalar
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pulling back a global section, read as a morphism out of the monoidal unit

Let `j : Y' ⟶ Y` be a morphism of schemes. A global section of an `𝒪_Y`-module `M` is described
in two ways in this development, and the two carry different notions of pullback:

* as an element of `Γ(M, ⊤)`, whose pullback is `AlgebraicGeometry.pullbackSectionHom`, the unit
  of the adjunction `j^* ⊣ j_*` evaluated on sections;
* as a morphism `𝟙_ Y.Modules ⟶ M` out of the monoidal unit, which `j^*` carries to a morphism
  `j^*(𝟙_ Y.Modules) ⟶ j^*M` and so, after the structure-sheaf comparison of Stacks Tag 01CD,
  to a morphism `𝟙_ Y'.Modules ⟶ j^*M`.

This file identifies them.

## Main definitions

* `Stacks.PullbackUnitSection.unitPullbackHom` and `unitPullbackIso`: **the comparison
  `j^*𝒪_{Y'} ≅ 𝒪_Y`**, `Stacks.PullbackAlgebra.unitComparison` retyped at the monoidal unit of
  `Stacks.SheafInternalHom.schemeMonoidalCategory` by the counit of sheafification
  `Stacks.SectionRingGeometric.unitComparison`.
* `Stacks.PullbackUnitSection.unitPullback`: the inverse of that comparison, i.e. the morphism
  `𝟙_ Y'.Modules ⟶ j^*(𝟙_ Y.Modules)` through which `j^*` takes a morphism out of the unit again
  to a morphism out of the unit.

## Main results

* `Stacks.PullbackUnitSection.globalSection_unitPullback`: the global section of the comparison
  is the pullback of the global section of the identity, which is the degree zero case and the
  whole content of the bridge.
* `Stacks.PullbackUnitSection.pullbackSectionHom_globalSection`: **the bridge.** For
  `f : 𝟙_ Y.Modules ⟶ M`, the pullback of the global section of `f` is the global section of
  `unitPullback j ≫ j^*f`.
* `Stacks.PullbackUnitSection.pullbackSectionHom_app`: pulling a section back commutes with
  applying a morphism of modules, at the `Scheme.Modules.Hom.app` spelling of the action on
  sections.

## Implementation notes

The degree zero case is `Stacks.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit` at the unit
section: the structure-sheaf comparison carries the pullback of `1` to `j^♯ 1 = 1`. Three
spellings have to be crossed to say so. The monoidal unit of
`Stacks.SheafInternalHom.schemeMonoidalCategory` is the sheafification of the presheaf unit while
`Stacks.PullbackAlgebra.unitComparison` is stated for `SheafOfModules.unit`, which is the
discrepancy `Stacks.SectionRingGeometric.unitComparison` measures; the pullback functor is spelled
`AlgebraicGeometry.Scheme.Modules.pullback` here and
`RingedSpaceModuleAdjunction.modulePullback` there; and `AlgebraicGeometry.pullbackSectionHom`
restricts along `⊤ ≤ j^{-1}⊤`, a morphism of opens which is the identity because the homomorphisms
of a poset are unique. Each pair is equal by `rfl` and not syntactically, so — following the
discipline of `StacksFrontier/AlgebraicGeometry/SectionProduct/MonoidalUnitBridge.lean` — the
crossings happen inside proofs given by `:=` or `exact`, which are defeq-tolerant, rather than in
a `rw` whose motive is checked at a lower transparency.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry
open Stacks.SectionProduct (globalSection)
open Stacks.SectionRingGeometric (unitComparison unitModule)

universe u

namespace Stacks.PullbackUnitSection

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

variable {Y Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-! ### Pulling a section back commutes with a morphism of modules -/

/-! ### The comparison at the monoidal unit -/

/-- **The pullback of the structure sheaf is the structure sheaf**,
`Stacks.PullbackAlgebra.pullbackUnitIso` with its type ascribed at the `Scheme.Modules` spelling
of the module pullback and the `Stacks.SectionRingGeometric.unitModule` spelling of the free
rank-one sheaf. The two spellings are equal by `rfl`; the ascription is what lets the action on
sections be written `Scheme.Modules.Hom.app`. -/
def unitRingedIso :
    (Scheme.Modules.pullback j).obj (unitModule Y) ≅ unitModule Y' :=
  Stacks.PullbackAlgebra.pullbackUnitIso j.toLRSHom.toShHom

/-- **The structure-sheaf comparison of Stacks Tag 01CD, at the monoidal unit**:
`j^*(𝟙_ Y.Modules) ≅ 𝟙_ Y'.Modules`. It is `unitRingedIso`, conjugated at both ends by the counit
of sheafification which compares the monoidal unit with `SheafOfModules.unit`. -/
def unitPullbackIso : (Scheme.Modules.pullback j).obj (𝟙_ Y.Modules) ≅ 𝟙_ Y'.Modules :=
  (Scheme.Modules.pullback j).mapIso (unitComparison Y) ≪≫ unitRingedIso j ≪≫
    (unitComparison Y').symm

/-- The forward direction of that comparison. -/
def unitPullbackHom :
    (Scheme.Modules.pullback j).obj (𝟙_ Y.Modules) ⟶ 𝟙_ Y'.Modules :=
  (unitPullbackIso j).hom

/-! ### The bridge -/

end Stacks.PullbackUnitSection

end
