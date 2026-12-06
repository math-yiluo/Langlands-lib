# Maps to and from stupid truncation

Module `StacksFrontier.Algebra.Homology.Embedding.StupidTrunc`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K be a homological complex in a category with zero objects and zero morphisms, and e an embedding of complex shapes. When e reflects the relation on indices, `stupidTrunc_d_eq` identifies the differential in degrees in its image with the original differential. When `e.IsTruncGE` holds (the image of e is closed under taking the next index), `stacksιStupidTrunc` includes the stupid truncation in K, by the degreewise comparison in the image and zero elsewhere. It is invertible in the image (`ιStupidTrunc_f`, `stacks_isIso_ιStupidTrunc_f`) and natural in K (`stupidTruncMap_ιStupidTrunc`). When `e.IsTruncLE` holds (the image is closed under taking the previous index), `stacksπStupidTrunc` projects K onto its stupid truncation by extending the identity on the restriction, and is invertible in the image (`stacks_isIso_πStupidTrunc_f`). The lemmas `ιStupidTrunc_f` and `stupidTruncMap_ιStupidTrunc` are about `stacksιStupidTrunc`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Embedding/StupidTrunc.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `HomologicalComplex.isIso_ιStupidTrunc_f` is `HomologicalComplex.stacks_isIso_ιStupidTrunc_f` here; `HomologicalComplex.isIso_πStupidTrunc_f` is `HomologicalComplex.stacks_isIso_πStupidTrunc_f` here; `HomologicalComplex.ιStupidTrunc` is `HomologicalComplex.stacksιStupidTrunc` here; `HomologicalComplex.πStupidTrunc` is `HomologicalComplex.stacksπStupidTrunc` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
