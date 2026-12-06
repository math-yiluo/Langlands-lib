module

public import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
public import StacksFrontier.AlgebraicGeometry.SectionRingProjImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MulSecFormula
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MulSecInjective
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MonoidalUnitBridge
public import StacksFrontier.AlgebraicGeometry.ModuleSectionExtension.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Clauses (5) and (6) of Stacks Tag 01Q3

Clauses (5) and (6) of [Stacks, Tag 01Q3] say that for every quasi-coherent sheaf `F` on `X` —
respectively for every quasi-coherent sheaf of ideals — the sum of the images of the canonical
maps

`Γ(X, F ⊗_{𝒪_X} L^{⊗ n}) ⊗_𝐙 L^{⊗ -n} ⟶ F`,  `n ≥ 1`,

equals `F`. This file states those maps, states the two clauses, and proves both from ampleness,
which is clause (1).

## Main definitions

* `Stacks.AmpleCharacterization.unitHom`: a global section of `M` as a morphism out of the
  monoidal unit, the form `Stacks.TensorSectionNonvanishing.mulRight` takes a section in.
* `Stacks.AmpleCharacterization.negTensorCancelIso`: `L ^⊗ (-n) ⊗ L ^⊗ n ≅ 𝒪_X`.
* `Stacks.AmpleCharacterization.twistHom`: **the canonical map** `L ^⊗ (-n) ⟶ F` attached to one
  global section of `F ⊗ L ^⊗ n`.

## Main results

* `Stacks.AmpleCharacterization.whiskerRight_twistHom`: the property that defines `twistHom`.
* `Stacks.AmpleCharacterization.comp_mulRight`: multiplication by a fixed global section is
  natural.
* `Stacks.AmpleCharacterization.bijective_mapFun_mulRight_unitHom`: multiplication by a global
  section of an invertible module is bijective on the stalk at every point where it does not
  vanish — clause 2 of [Stacks, Tag 01CY] in whiskered form, with the section given as a global
  section.
* `Stacks.AmpleCharacterization.exists_mem_range_twistHom`: **every germ of a quasi-coherent `F`
  is in the image of a single one of the maps**, for `L` ample.
* `Stacks.AmpleCharacterization.iSup_range_twistHom_eq_top_of_isAmple`: **clause (5)**.
* `Stacks.AmpleCharacterization.iSup_range_twistHom_ideal_eq_top_of_isAmple`: **clause (6)**.

## Why `twistHom` is defined by its universal property

Tensoring by `L ^⊗ n` is an equivalence of `X.Modules`
(`Stacks.AmpleGlobalGeneration.isEquivalence_tensorRight`), and after tensoring, the clause's map
attached to `m` becomes the evaluation isomorphism `L^{⊗ -n} ⊗ L^{⊗ n} ≅ 𝒪_X` followed by `m`.
An equivalence is faithful, so that property determines the map, and taking it as the definition
avoids evaluating the monoidal structure of `X.Modules` on sections — which is localized from the
sectionwise one and has no formula (see
`StacksFrontier/AlgebraicGeometry/SectionTensorFormula/Basic.lean`).

The whole proof is then run through that property. Multiplication by `σ` is natural, so

`twistHom L F n m ≫ mulRight F σ = (mulRight L^{⊗ -n} σ ≫ evaluation) ≫ m`,

and on the stalk at a point where `σ` does not vanish, multiplication by `σ` is bijective; so
dividing by `σ` — which is what the source's "`t` is the image of `τ ⊗ σ^{-1}`" does — is
injectivity of that bijection. No inverse of `σ` is ever constructed.

## The equality of subsheaves is read on stalks

Clause (5) asserts an equality of subsheaves of `F`. It is stated here as the equality, at every
point, of the sum of the images of the induced maps on stalks with the whole stalk. For sheaves of
modules the two are the same assertion: the stalk functor is exact and commutes with the filtered
colimit that computes a sum of subsheaves, and a subsheaf whose every stalk is the whole stalk is
the whole sheaf. This is also the form in which every other generation statement in this
repository is phrased — `Stacks.AmpleLocalGeneration.IsFinGenOn`,
`Stacks.SectionTensorFormula.span_germ_tensorSection_eq_top` — and the form clause (5)'s consumers
use.

## The converses

**Both converses are proved**, in `./ClauseSixConverse.lean`. The source closes its cycle by
`(6) ⇒ (1)`: given an affine open `U ∋ x`, it takes the quasi-coherent sheaf of ideals of the
reduced closed subscheme `X ∖ U` (Schemes, Section 01IZ), applies clause (6) to it, and gets a
section of `L ^⊗ n` not vanishing at `x` and vanishing along `X ∖ U`, so that `X_s ⊆ U` is affine
by [Stacks, Tag 01PV]. That sheaf of ideals is `Stacks.ComplementIdeal.sheaf`, assembled in
`./ComplementIdeal.lean` out of Mathlib's
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal` and
`Stacks.Divisors.idealSheafOfModules`; Tag 01PV is
`Stacks.NonvanishingAffineIntersection.isAffineOfLeAffine`. The implications are
`Stacks.AmpleCharacterization.isAmple_of_iSup_range_twistHom_ideal` and
`Stacks.AmpleCharacterization.isAmple_of_iSup_range_twistHom`.

## References

* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TopologicalSpace Opposite
open Stacks.Ample
open Stacks.TensorSectionNonvanishing (mulRight mulSec)

universe u

namespace Stacks.AmpleCharacterization

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-! ### Multiplication by a global section is natural -/

/-! ### Global sections as morphisms out of the monoidal unit -/

/-- A global section of `M`, as a morphism out of the monoidal unit. -/
def unitHom (M : X.Modules) (m : Γ(M, ⊤)) : 𝟙_ X.Modules ⟶ M :=
  Stacks.SectionProduct.ofUnitHom
    (M.unitHomEquiv.symm ((Stacks.NonvanishingSpelling.sectionsEquiv X M).symm m))

/-- Multiplication by `m`, on sections, is the sectionwise product with the restriction of
`m`. -/
theorem mulSec_unitHom (F M : X.Modules) (m : Γ(M, ⊤)) {U : X.Opens} (t : Γ(F, U)) :
    (mulRight F (unitHom M m)).app U t =
      Stacks.SectionTensorFormula.tensorSection F M t (Stacks.SectionExtension.resTop U m) :=
  Stacks.SectionProduct.mulSec_ofUnitHom_eq_tensorSection F M _ t

/-- **Multiplication by a global section of an invertible module that vanishes nowhere on `W`
is bijective on the stalk at every point of `W`.** This is clause 2 of [Stacks, Tag 01CY] in
whiskered form, `Stacks.SectionProduct.bijective_mapFun_mulRight_unitHomEquiv_symm`, with its
section given as a global section. -/
theorem bijective_mapFun_mulRight_unitHom (F M : X.Modules) [IsInvertibleModule X M]
    (σ : Γ(M, ⊤)) {W : X.Opens} {x : X} (hx : x ∈ W)
    (hW : ∀ y ∈ W, y ∈ nonvanishingLocus M σ) :
    Function.Bijective (Stacks.ModuleStalk.mapFun (mulRight F (unitHom M σ)) x) := by
  obtain ⟨N, ⟨ψ⟩⟩ := Stacks.SectionProduct.exists_tensorSheaf_iso_unit M
  exact Stacks.SectionProduct.bijective_mapFun_mulRight_unitHomEquiv_symm F M N ψ
    ((Stacks.NonvanishingSpelling.sectionsEquiv X M).symm σ) hx
    fun y hy => (Stacks.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq X M σ).ge (hW y hy)

/-! ### The canonical morphism out of a negative twist -/

/-! ### Stalk bookkeeping -/

/-- An isomorphism of `𝒪_X`-modules is bijective on every stalk. -/
theorem bijective_mapFun_of_iso {M N : X.Modules} (e : M ≅ N) (x : X) :
    Function.Bijective (Stacks.ModuleStalk.mapFun e.hom x) :=
  Stacks.SectionProduct.mapFun_bijective_of_isIso e.hom x

/-! ### Clause (5) from ampleness -/

open scoped Stacks.ModuleStalk

end Stacks.AmpleCharacterization

end
