# Retracts of zero objects

Module `StacksFrontier.CategoryTheory.Triangulated.ZeroRetract`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `IsZero.of_retract` says that a retract of a zero object is zero. The composite on the zero object is its identity by uniqueness of endomorphisms, so the two retraction maps are inverse isomorphisms. No assumption of zero morphisms is needed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/ZeroRetract.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
