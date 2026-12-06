# Shifts of K-flat models in the homotopy category

Module `StacksFrontier.Homology.KFlat.BifunctorShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instances `kFlatObjects_isStableUnderShift` and `kFlatObjectsLeft_isStableUnderShift` register that both K-flat object properties are stable under integer shifts. They are obtained from the triangulatedness of the respective object properties, so the K-flat full subcategories inherit the shifts of their ambient homotopy categories.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
