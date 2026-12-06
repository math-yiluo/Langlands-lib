# The abelian category of quasi-coherent sheaves

Module `StacksFrontier.AlgebraicGeometry.Properties.GabberResult.Abelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`quasicoherentModules_abelian` makes the full subcategory of quasi-coherent module sheaves on any scheme abelian. It contains a zero object and is closed under ambient kernels and cokernels. Binary products remain quasi-coherent (`isQuasicoherent_binaryProduct`) because they agree with binary coproducts in the ambient abelian category, and this gives closure under finite products.

By `quasicoherentModules_abelian_toPreadditive`, the induced addition of morphisms is the usual one for sheaves of modules. The file proves that the category is abelian, not that it has a generator.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [077P](https://stacks.math.columbia.edu/tag/077P) | `quasicoherentModules_abelian` | grothendieck_qcoh |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/GabberResult/Abelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
