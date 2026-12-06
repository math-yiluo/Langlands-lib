# The ideal sheaf and inclusion used for décalage

Module `StacksFrontier.AlgebraicGeometry.Divisors.EtaQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed subscheme D ⊆ X given by ideal-sheaf data, `idealSheaf` is the sheaf of 𝒪_X-modules defined as the kernel of 𝒪_X → i_*𝒪_D, where i is the inclusion. The map `idealSheafι` to the structure sheaf is the kernel inclusion.

These abbreviations do not require D to be effective Cartier. The quasi-coherence theorem for the décalage discussed in the module docstring is not a result of this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EtaQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 4 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
