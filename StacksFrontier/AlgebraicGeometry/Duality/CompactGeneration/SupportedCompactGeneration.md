# Detection and a restriction unit for a cover by two opens

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.SupportedCompactGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let two open immersions j_A : A → Y and j_B : B → Y cover Y. The theorem `isIso_of_isIso_derivedRestrict_two` proves a map of derived objects is invertible if both restrictions are invertible, by the local detection theorem for a cover indexed by two elements.

Suppose Y is quasi-compact, j_A is quasi-compact, and the overlap is given by a pullback square of the two open immersions. For N with quasi-coherent cohomology whose restriction to B vanishes, `isIso_unit_of_isZero_restrict_two` shows that the unit N → Rj_{A,*}(N|_A) is invertible. On A this follows from the invertible counit; on B the source vanishes by hypothesis and the target by base change to the overlap.

These are two-open comparison results, not the supported compact-generation induction announced in the module docstring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/SupportedCompactGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 3 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
