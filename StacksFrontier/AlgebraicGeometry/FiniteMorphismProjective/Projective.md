# A finite morphism is projective

Module `StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite morphism `f : X ⟶ S`, the instance `isFiniteType_structurePushforward` shows that `structurePushforward f`, the direct image f_*𝒪_X, is of finite type, by the imported `isFiniteType_pushforward_of_isFinite`. This module is quasi-coherent since `f` is affine. The imported morphism `embedding f` is a closed immersion (`isClosedImmersion_embedding`) into `Projₛ(Sym(f_*𝒪_X))` over `S` (`embedding_comp_toBase`), so `isProjective_of_isFinite` gives `StacksIsProjective f` with that module and immersion, the graded pieces of the symmetric algebra being quasi-coherent by `Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent`.

This is Stacks Project Tag 0B3I over an arbitrary base. The conclusion is projectivity in the projective-bundle sense, not a closed immersion into one projective space over `S`. The separate statement over an affine base announced in the module docstring is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B3I](https://stacks.math.columbia.edu/tag/0B3I) | `isProjective_of_isFinite` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.5.5 | `isProjective_of_isFinite` | more general |
| EGA | II 6.1.11 | `isProjective_of_isFinite` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteMorphismProjective/Projective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FiniteMorphismProjective.isProjective_of_isFinite_of_isAffine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
