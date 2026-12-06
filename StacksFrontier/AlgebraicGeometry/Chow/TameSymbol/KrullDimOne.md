# The Krull dimension bound for a one-dimensional ring

Module `StacksFrontier.AlgebraicGeometry.Chow.TameSymbol.KrullDimOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `A`, `krullDimLE_one_of_ringKrullDim_eq_one` turns the equality `ringKrullDim A = 1` into `Ring.KrullDimLE 1 A`. The proof rewrites the characterization of the latter as an inequality and applies reflexivity. Neither locality nor Noetherianity is required. The module docstring also announces the tame symbol ∂_A : Q(A)^* × Q(A)^* → κ(𝔪)^* of a one-dimensional Noetherian local ring and its properties (Stacks 0EAL, 0EAM, 0EAN, 0EAP, 0EAH); none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/TameSymbol/KrullDimOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 1 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
