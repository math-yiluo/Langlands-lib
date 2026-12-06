# Grothendieck abelian categories of modules on a site

Module `StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C : Type u` with `Category.{v} C` carry a topology `J`, and let `Rp : Cᵒᵖ ⥤ RingCat.{r}` be a presheaf of rings. `presheafModulesGrothendieck` shows that `PresheafOfModules.{max u v r t} Rp` is Grothendieck abelian, for any `t`; `sheafModulesGrothendieck` shows the same for `SheafOfModules.{max u v r t} R` with `R` a sheaf of rings. The site, ring and module universes are independent.

`tensorPresheaf` is the sectionwise extension of scalars `F ↦ R ⊗_ℤ F` from abelian presheaves to presheaves of modules, and `tensorPresheafLift` the `R`-linear map out of it determined by an additive map out of `F`. `freeRepresentable U` is the free abelian presheaf on `yoneda.obj U`, lifted with `ULift`. By `exists_tensorPresheafLift_eval`, every section of a presheaf of modules over `U` is the image of the canonical generator under some map from `R ⊗_ℤ freeRepresentable U`; hence these modules form a separating family (`freeRepresentables_isSeparating`), and their coproduct is a separator. Exactness of filtered colimits is checked after forgetting to abelian presheaves, since the forgetful functor preserves colimits and preserves and reflects finite limits. For a sheaf of rings everything passes to sheaves of modules through the sheafification adjunction, whose left adjoint is exact.

The instances `coefficientSheafification` and `coefficientLocallyBijective` give sheafification of abelian presheaves and `J.WEqualsLocallyBijective` in any coefficient universe `t` with `UnivLE.{u, t}` and `UnivLE.{v, t}`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 3.2.1 | `presheafModulesGrothendieck` | more general |
| SGA | 3 I 5.2 | `presheafModulesGrothendieck` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/GrothendieckAbelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.tensorPresheafLift_app_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
