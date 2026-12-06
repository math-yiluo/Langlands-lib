# Existence of property (I) resolutions

Module `StacksFrontier.Algebra.DifferentialGraded.Module.PropertyIResolutionExists`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any right DG module M over a DG algebra A over a commutative ring, `DifferentialGradedModule.exists_propertyI_resolution` (Tag 09KU) gives a map M → I that is a quasi-isomorphism of the underlying complexes, with `Nonempty (PropertyIFiltration I)`, the library's form of property (I). It takes I to be `resolutionTotal M`, the product totalization of the shifted resolution tower, and the map to be `resolutionAug M`. Quasi-isomorphism of the augmentation (`quasiIso_resolutionAug`) and the property (I) filtration of the totalization (`resolutionPropertyIFiltration`), both from other files, supply the two assertions. The algebra and the modules lie in the universe of the base ring, as `PropertyIFiltration` requires. The existence statement does not select a filtration functorially.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KU](https://stacks.math.columbia.edu/tag/09KU) | `exists_propertyI_resolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/PropertyIResolutionExists.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
