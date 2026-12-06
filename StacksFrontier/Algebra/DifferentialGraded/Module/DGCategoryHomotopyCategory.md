# Homotopy categories of right DG modules and of their DG category

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DGCategoryHomotopyCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring, `DifferentialGradedModule.homotopyCategoryHomEquiv` identifies homotopy classes of DG maps L → M with degree-zero cohomology classes in the DG Hom of L and M. The representative of a map is the closed degree-zero map with the same underlying linear map, as recorded in `homotopyCategoryHomEquiv_map`.

A DG homotopy gives a degree −1 homogeneous map (`homotopyToHomogeneousMap`) whose differential is the difference of the cocycles (`cocycleOfHom_homotopic`); conversely a degree −1 map with that differential is a homotopy between the corresponding homomorphisms (`homOfCocycle_homotopic`). Thus the representative correspondence descends in both directions. It assembles into `homotopyCategoryEquivalence`, identity on objects and acting by that bijection on Hom sets. These are homotopy categories, before localization at quasi-isomorphisms.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homotopyCategoryHomEquiv` | homotopy_category |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homotopyCategoryHomEquiv_map` | homotopy_category |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homotopyCategoryEquivalence` | homotopy_category |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homotopyCategoryEquivalence_obj` | homotopy_category |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homotopyCategoryEquivalence_map` | homotopy_category |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DGCategoryHomotopyCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
