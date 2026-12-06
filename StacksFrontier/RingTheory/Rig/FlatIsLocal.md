# Transport of adic completions along ring equivalences

Module `StacksFrontier.RingTheory.Rig.FlatIsLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring isomorphism `e : R ≃+* S` taking I onto J, `adicCompletionCongr` constructs a ring equivalence between the I-adic completion of R and the J-adic completion of S. Mapping the ideal equality back by the inverse shows that it takes J onto I. The two induced completion maps are inverse by their composition and identity laws.

The module docstring announces Stacks 0GGU, that rig-flatness is a local property of morphisms of Noetherian adic rings, together with the definitions and lemmas behind it; none of these is in the file, which holds only `adicCompletionCongr`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Rig/FlatIsLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 1 are kept. The 30 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 7 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
