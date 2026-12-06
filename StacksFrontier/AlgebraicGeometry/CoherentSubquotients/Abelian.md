# Coherence of a kernel

Module `StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a locally Noetherian scheme and F and G coherent 𝒪_X-modules. For any morphism φ : F ⟶ G, `isCoherent_kernel` gives coherence of its kernel ([Stacks, Tag 01Y0](https://stacks.math.columbia.edu/tag/01Y0), kernel clause). The proof applies the imported ringed-space theorem `SheafOfModules.kernel_isCoherent` directly, so the Noetherian hypothesis is carried but not used.

The module docstring also announces coherence of cokernels and of extensions and the abelian category of coherent modules; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Y0](https://stacks.math.columbia.edu/tag/01Y0) | `isCoherent_kernel` | kernel |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentSubquotients/Abelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isCoherent_X₂_of_shortExact`, `AlgebraicGeometry.isCoherent_cokernel`, `AlgebraicGeometry.isWeakSerreClass_coherentModules`, `AlgebraicGeometry.nonempty_abelian_coherentModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
