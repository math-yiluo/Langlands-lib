# Local dimensions and Nagata stalks

Module `StacksFrontier.AlgebraicGeometry.NormalizationQuotient.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ringKrullDim_stalk_le_topologicalKrullDim` bounds the Krull dimension of the local ring `𝒪_{X,x}` by the topological Krull dimension of the scheme `X`. The stalk dimension is the coheight of `x`; under the order correspondence with irreducible closed subsets this is bounded by the supremum of their coheights. `stalk_isNagataRing` proves that the local rings of a Nagata scheme are Nagata (`StacksIsNagataRing`), viewing a stalk as a localization of the coordinate ring of a Nagata affine neighbourhood. The module docstring describes the normalization quotient `ν_* 𝒪_{X^ν} / 𝒪_X`, its stalks and related results; none of these is in the file, which holds only these two lemmas.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NormalizationQuotient/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
