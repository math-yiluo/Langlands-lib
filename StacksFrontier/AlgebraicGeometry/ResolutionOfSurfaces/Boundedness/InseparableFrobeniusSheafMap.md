# The Frobenius map on pushforward structure sheaves

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableFrobeniusSheafMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `π : Y ⟶ X` be finite and surjective between integral schemes, with `X` normal and `K(X)` of prime characteristic `p`. Assume every `p`-th power in `K(Y)` comes from `K(X)`. `exists_frobenius_section` lifts the `p`-th power of a section of `𝒪_Y` on `π⁻¹U` to a section of `𝒪_X` on `U`. The generic lift is integral over every local ring of `X` at a point of `U` because the map is finite; normality makes it a regular section. `frobeniusApp` takes that section, and `germ_frobeniusApp` computes its generic value in `K(Y)`. Injectivity into the function field (`sections_ext_of_map`) proves additivity and compatibility with restrictions (`frobeniusApp_add`, `frobeniusApp_zero`, `frobeniusApp_res`, packaged as `frobeniusAddHom`), giving `frobeniusHom` from the underlying abelian sheaf of `π_* 𝒪_Y` to that of `𝒪_X`, with components `frobeniusApp` (`frobeniusHom_app`). The map is only additive; no `𝒪_X`-linearity or multiplicativity is proved, and the module docstring lists a multiplicativity lemma that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableFrobeniusSheafMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SeparableGoUp.frobeniusApp_mul`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
