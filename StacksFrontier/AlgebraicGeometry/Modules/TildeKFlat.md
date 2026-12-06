# The associated sheaf complex of a K-flat complex

Module `StacksFrontier.AlgebraicGeometry.Modules.TildeKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring A, a point x ∈ Spec A, and an A-module M, `specStalkAlgEquiv` identifies the `RingCat`-valued structure stalk (`specStructureStalk`, the stalk ring of `AlgebraicGeometry.SheafOfModules.stalkFunctor`) with the `CommRingCat`-valued one as A-algebras, so that this stalk ring is the localization A_𝔭 at the prime x (`isLocalization_specStructureStalk`), and `isBaseChange_tilde_toStalk` identifies the germ map from M to the stalk of M̃ with extension of scalars along `toSpecStructureStalk : A → 𝒪_{Spec A,x}`. `tildeStalkIso` is the resulting stalk isomorphism and `tildeStalkIso_naturality` shows compatibility with module maps.

For a ℤ-indexed cochain complex K of A-modules, `tildeStalkComplexIso` identifies the stalk complex of the degreewise associated sheaf complex `tildeComplexMod K` with the scalar extension of K to 𝒪_{Spec A,x}. The module comparison in each degree commutes with the differential by naturality. `kFlat_tilde` deduces K-flatness of K̃ (`Stacks.SheafOfModules.IsKFlat`, over the structure sheaf read as `specCommRingSheaf A`) from K-flatness of K (`CochainComplex.StacksKFlat`): scalar extension preserves K-flatness, and the comparison yields K-flatness at every stalk, where the stalkwise criterion applies. This is one direction, with no boundedness requirement in the theorem. The module docstring mentions a lemma `specCommRingSheaf_eq` that is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DV](https://stacks.math.columbia.edu/tag/08DV) | `kFlat_tilde` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/TildeKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 26 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.module_specStructureStalk_stalkObj`, `AlgebraicGeometry.specCommRingSheaf_eq`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
