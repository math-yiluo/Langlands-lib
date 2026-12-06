# Closed immersions of ringed spaces

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism i : Z ⟶ X of ringed spaces, both universe levels equal, `idealSheaf i` is the kernel of the structure map 𝒪_X ⟶ i_* 𝒪_Z, regarded as a morphism of sheaves of 𝒪_X-modules. The class `IsClosedImmersion i` (the library's own notion for ringed spaces, not Mathlib's for schemes) asks for three conditions, which `isClosedImmersion_iff` restates: the underlying map is a closed embedding, the structure map is an epimorphism of sheaves of 𝒪_X-modules, and `idealSheaf i` admits `SheafOfModules.LocalGeneratorsData`. The epimorphism condition is a sheaf condition, not surjectivity on the sections over every open; `epi_structureSheafHom` provides it as an instance. `isLocallySurjective_structureSheafHom` shows that for a closed immersion the structure map is locally surjective on sections, by the criterion that an epimorphism of sheaves of modules is locally surjective. The section-by-section form of this fact announced in the module docstring is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01C2](https://stacks.math.columbia.edu/tag/01C2) | `IsClosedImmersion` |  |
| [01HK](https://stacks.math.columbia.edu/tag/01HK) | `IsClosedImmersion` | the same three conditions for a morphism of locally ringed spaces |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.exists_covering_structureSheafHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
