# Extension of scalar maps and the empty Koszul complex

Module `StacksFrontier.Homology.DerivedComplete.KoszulTensorVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `A`, `extendMap_smul_id` identifies the extension of `a • 𝟙 C` on a chain complex `C` indexed by `ℕ` with `a • 𝟙` on its extension to `ℤ`-indexed cochain complexes along `ComplexShape.embeddingDownNat` (`n ↦ -n`). The component equation follows on the image of the embedding and is automatic on the added zero terms.

`koszul_empty_iso_single` identifies, in any chosen model of `D(A)`, the image of the Koszul complex of the empty sequence, extended along that embedding, with `A` in degree zero. It compares the complex with the single-term chain complex and extends the comparison. The private abbreviations `ConeBridge.E` (the embedding) and `ConeBridge.C` (the cochain mapping cone of the extension of a map of chain complexes) are only set up; nothing is proved about them.

All four declarations are private. The module docstring announces the detection of positive cohomology of a derived complete complex by Koszul complexes and the derived Nakayama lemma; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedComplete/KoszulTensorVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 4 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
