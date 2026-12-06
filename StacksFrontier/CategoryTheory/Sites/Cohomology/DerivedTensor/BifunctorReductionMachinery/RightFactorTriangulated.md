# Triangulated totalization with a fixed right factor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive bifunctor with totals for all pairs, fixing a cochain complex in the second slot gives a functor in the first slot on homotopy categories. The homotopy descent is `bifunctorPhiR`, with quotient comparison `bifunctorPhiRFactors` and shift structure `bifunctorXiR`.

The operation `ΨcochR` transports arbitrary cochains, respecting composition and the cochain differential. Its first-factor formula is sign-free in the convention used for the total differential. The cone construction `bifunctorMappingConeIsoR` uses that transport to compare cone inclusions and projections. The corresponding triangle isomorphism identifies the connecting maps via the shift structure, giving `bifunctorPhiR_isTriangulated` after homotopy descent. The constructions assume zero objects and binary biproducts in all three categories (`bifunctorPhiR_isTriangulated` only in the varying and target ones).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.3.3 | `bifunctorPhiR` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BifunctorReductionMachinery/RightFactorTriangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Tensor.Reduction.bifunctorPhiR_additive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
