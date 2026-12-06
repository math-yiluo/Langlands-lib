# Existence of a K-flat resolution on a ringed site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.Resolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.SheafOfModules.exists_kFlat_quasiIso`: on a ringed site whose morphism and ring universes agree, with sheafification of abelian sheaves, additive tensor products and existing tensor-product total complexes, every complex of module sheaves receives a quasi-isomorphism from a K-flat complex, giving the stated existence part of Tag 06YS. It is the case of `Stacks.SheafOfModules.KFlatResolution.exists_kFlat_quasiIso_ofSize`, whose ladder resolves upper truncations by bounded-above complexes of flat modules supplied by a flat cover, rather than by sums of extensions by zero of slice structure sheaves. Every stage is then K-flat, the colimit of the ladder remains K-flat, and it maps to the original complex by a quasi-isomorphism. The file does not assert that the K-flat complex has flat terms or that the quasi-isomorphism is termwise surjective.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YS](https://stacks.math.columbia.edu/tag/06YS) | `exists_kFlat_quasiIso` | existence of a K-flat resolution |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/Resolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
