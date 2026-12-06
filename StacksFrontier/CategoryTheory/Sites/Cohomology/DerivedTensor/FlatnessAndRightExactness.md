# Flatness and right exactness in both tensor orders

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.FlatnessAndRightExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemmas `preservesColimits_sheafTensorObj` and `preservesColimits_sheafTensorFlipObj` show that tensoring with a fixed sheaf on either side preserves colimits of size bounded by the section universe, and the finite versions give right exactness. The right-factor case follows from the left-factor result by the braiding.

The two lemmas `exactFunctor_sheafTensorFlip_of_isFlat` and `isFlat_of_exactFunctor_sheafTensorFlip` identify flatness with exactness of tensoring on the right by that sheaf. Braiding then gives `exact_sheafTensorObj_of_isFlat` for tensoring on the left. The sheaf of rings and the module sections share a universe, independent of the site universes, with weak sheafification and the local-bijection condition.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.5 | `preservesColimits_sheafTensorFlipObj` | partial, tensor product |
| EGA | 0 4.1.5 | `preservesFiniteColimits_sheafTensorFlipObj` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/FlatnessAndRightExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
