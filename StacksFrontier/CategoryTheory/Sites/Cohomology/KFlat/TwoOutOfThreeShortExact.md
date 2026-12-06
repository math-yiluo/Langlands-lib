# Tensoring a short exact sequence with flat quotient

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.TwoOutOfThreeShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site, with `HasSheafify J AddCommGrpCat`, `J.WEqualsLocallyBijective AddCommGrpCat` and the sheaf tensor product additive in each variable. For a short exact sequence `Q` of module sheaves whose third term is flat, `shortExact_map_sheafTensor_obj` proves that tensoring on the left with any module sheaf `G` leaves the sequence short exact (Tag 03EX with `G` as the left factor). The proof transports `FlatCover.shortExact_map_sheafTensorFlipObj`, which tensors with `G` on the right, through the tensor braiding `sheafTensorBraiding`. The module docstring announces two-out-of-three for K-flat complexes in a short exact sequence, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TwoOutOfThreeShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
