# Tensor with a K-flat right factor preserves quasi-isomorphisms

Module `StacksFrontier.Homology.KFlat.QuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The functor that tensors cochain complexes on the right by a fixed K-flat complex preserves quasi-isomorphisms in the homotopy category. The theorem `kFlat_tright_preserves_quasiIso` uses triangulatedness of that total tensor functor and its preservation of acyclic objects by K-flatness. As a quasi-isomorphism is a map whose cone is acyclic, the image map is again a quasi-isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Y0](https://stacks.math.columbia.edu/tag/06Y0) | `kFlat_tright_preserves_quasiIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/QuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.kFlat_tright_preserves_quasiIso` is `CochainComplex.StacksKFlat.kFlat_tright_preserves_quasiIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
