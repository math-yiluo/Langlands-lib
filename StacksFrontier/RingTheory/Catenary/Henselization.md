# Catenarity is invariant under ring isomorphism

Module `StacksFrontier.RingTheory.Catenary.Henselization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`StacksDraft.Catenary.isCatenary_of_ringEquiv`: if e : R ≃+* S is an isomorphism of commutative rings and R satisfies `Ring.IsCatenary`, then so does S. The isomorphism induces an order isomorphism of prime spectra, whose range is everything and so order-connected, and `Stacks.Catenary.SurjectiveImage.IsCatenaryAt.of_image` pulls the chain conditions back along it.

The module docstring announces results on henselizations and geometrically normal formal fibres (Tag 0C2F) and on the Krull dimension of a henselization; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Catenary/Henselization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
