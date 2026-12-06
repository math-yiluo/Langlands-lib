# Left resolutions by a class of objects

Module `StacksFrontier.Algebra.Homology.Resolution.Defs.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Definitions

In a category C with a zero object and zero morphisms, `CategoryTheory.ObjectProperty.LeftResolution P Z` consists of an ℕ-indexed chain complex F with homology in every degree, all the terms satisfying P, and a quasi-isomorphism π : F ⟶ Z[0]. Here Z[0] is the chain complex concentrated in degree zero, so π encodes the augmentation of the left resolution. The homology and quasi-isomorphism fields are available as instances. If every term is projective, `LeftResolution.toProjectiveResolution` packages the same complex and augmentation as a Mathlib projective resolution of Z.

For a ring R and an R-module M, `ModuleResolution` bundles an ℕ-indexed chain complex of R-modules with homology and a quasi-isomorphism to M[0]. `FreeModuleResolution` adds freeness of each term, and `FiniteFreeModuleResolution` further requires finite generation of each term. These are structures; unlike for `LeftResolution`, their homology and quasi-isomorphism fields are not instances. The two equivalences between existence statements for such resolutions that the module docstring announces are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00LQ](https://stacks.math.columbia.edu/tag/00LQ) | `LeftResolution` |  |
| [00LQ](https://stacks.math.columbia.edu/tag/00LQ) | `ModuleResolution` | resolution |
| [00LQ](https://stacks.math.columbia.edu/tag/00LQ) | `FreeModuleResolution` | free resolution |
| [00LQ](https://stacks.math.columbia.edu/tag/00LQ) | `FiniteFreeModuleResolution` | finite free resolution |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.1.8 | `ModuleResolution` | special case |
| EGA | 0 11.4.1 | `FreeModuleResolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/Defs/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 26 are kept. The 2 left out are not needed by the results for which the extract is made: `nonempty_finiteFreeModuleResolution_iff`, `nonempty_freeModuleResolution_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
