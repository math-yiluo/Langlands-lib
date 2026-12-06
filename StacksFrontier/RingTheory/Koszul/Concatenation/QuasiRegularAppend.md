# Reindexing the quasi-regularity test

Module `StacksFrontier.RingTheory.Koszul.Concatenation.QuasiRegularAppend`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds two private lemmas on the canonical map `quasiRegularCanonicalMap` of a finite sequence, with the ring itself as coefficient module. `Koszul.bijective_quasiRegularCanonicalMap_congr` says that its bijectivity does not change when the index type `Fin c'` is cast to `Fin c` along an equality `c' = c`. `Koszul.isQuasiRegular_ofFn_iff` says that `RingTheory.Sequence.IsQuasiRegular R (List.ofFn f)` holds exactly when the canonical map of `f : Fin c → R` is bijective; it follows from the first lemma applied to the length of `List.ofFn f`.

The module docstrings announce the coefficient calculus of the canonical map and the quasi-regularity of a concatenation with an H₁-regular tail (Tag 0667); neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Concatenation/QuasiRegularAppend.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 2 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
