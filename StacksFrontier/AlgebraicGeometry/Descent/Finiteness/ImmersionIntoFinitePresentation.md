# Immersing a finite-type scheme into one of finite presentation

Module `StacksFrontier.AlgebraicGeometry.Descent.Finiteness.ImmersionIntoFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be locally of finite type and assume that `X` is quasi-compact and quasi-separated. The theorem `exists_finitePresentation_isImmersion` (Tag 01ZE) factors `f` as an immersion into a scheme of finite presentation over `S`. No quasi-compactness or quasi-separatedness of `S` is required.

The proof uses absolute finite-type approximation of `X` as a limit of schemes of finite type over the integers with affine transition maps. It refines finitely many affine charts at a stage so that their inverse images lie over chosen affine opens of `S`. On each chart choose finite algebra generators for the map to its base open. The colimit description of sections allows all these generators to be represented at one later stage.

The ambient scheme is that stage pulled back to `S` over the integers, so it is of finite presentation over `S`. On each of the chosen chart opens the map from `X` induces a surjection on rings of sections: its image contains the chosen generators. Thus it is a closed immersion on those chart neighborhoods. Their union contains the image of `X`, giving the asserted immersion, not necessarily a globally closed immersion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZE](https://stacks.math.columbia.edu/tag/01ZE) | `exists_finitePresentation_isImmersion` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.2.8 | `compactSpace_and_quasiSeparatedSpace_of_locallyOfFiniteType` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Finiteness/ImmersionIntoFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
