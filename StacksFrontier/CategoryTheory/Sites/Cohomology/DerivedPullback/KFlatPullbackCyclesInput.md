# Flat cycles of acyclic K-flat complexes of flat sheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.KFlatPullbackCyclesInput`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`cyclesIsFlat` establishes `CyclesIsFlat` for modules on the indicated ringed topos: in an acyclic K-flat complex of flat modules, every cycle is flat. The kernel-flatness result applies to the differential in every degree, and the canonical kernel isomorphism transports flatness to the chosen cycle object.

The hypotheses include sheafification and its locally bijective characterization, the ring-forgetful sheaf comparison, and additivity and existence of the tensor-complex bifunctor. The complex is assumed both K-flat and termwise flat. The kernel-flatness result is Tag 0G7C, and the three universes of the ringed topos are independent. The module docstring also announces two K-flatness results for pullbacks of complexes; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackCyclesInput.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.DerivedPullback.KFlatPullback.kFlat_pullbackComplex_of_acyclic`, `Stacks.Sheaves.DerivedPullback.KFlatPullback.kFlat_pullbackComplex_of_pullbackPreserves`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
