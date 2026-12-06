# Scalar multiplication on homology of a complex

Module `StacksFrontier.Homology.DerivedComplete.PrincipalTorsionTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `ℤ`-indexed cochain complex `C` of modules over a commutative ring `R`, `homologyMap_smul_id` identifies the map on `Hᵖ(C)` induced by `r • 𝟙 C` with scalar multiplication by `r`. This is checked through the linear short-complex homology construction. In any chosen model of the derived category, `homologyFunctor_map_Q_smul_id` computes `Hᵖ(Q(r • 𝟙 C))` in the same way by the natural isomorphism between homology before and after localization.

Both lemmas are private. The module docstring announces the power-torsion and cone towers and their Mittag-Leffler comparison; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedComplete/PrincipalTorsionTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 2 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
