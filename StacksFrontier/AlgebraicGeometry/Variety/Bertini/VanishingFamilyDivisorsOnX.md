# The full linear system and the sections on a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingFamilyDivisorsOnX`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, `f : X → Spec k`, invertible L, integer n, and the subscheme Z of an ideal sheaf, `Stacks.SectionsVanishingOnSubscheme.subschemeSections` is the k-space of global sections of `L^(⊗n)|_Z`, with the field action coming from `Z → X → Spec k`.

When the k-space of sections of `L^(⊗n)` on X is finite dimensional, `ambientFamilyDivisors` uses that whole space, the identity map to sections, and a finite basis to define a linear system on X. The definition does not impose generation or immersiveness and does not construct the subsystem vanishing on Z. The module docstring announces that subsystem, the parameter space it shares with this one, a 1-jet surjection and a general-position open; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/VanishingFamilyDivisorsOnX.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
