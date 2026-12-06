# Extension by zero along an embedding of complex shapes

Module `StacksFrontier.Homology.DerivedIndexing.Extend`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given an embedding `e : c.Embedding c'` of complex shapes and an additive functor `F` between preadditive categories with zero objects, `mapExtendNatIso` identifies applying `F` and then extending by zero with extending first and applying the functor termwise. In degrees in the image of `e` the comparison (`mapExtendXIso`) uses the original term; elsewhere it compares zero objects. Its compatibility with differentials and with morphisms gives `mapExtendIso` and the natural isomorphism. `mapExtendIsoSymm` and `mapExtendIsoSymm_naturality` give the reversed comparison for a functor preserving zero morphisms.

`mapExtendHomotopyNatIso` descends the additive comparison via the homotopy quotient, assuming `e.IsRelIff`. In a preadditive category with zero and homology, `extendHomologyNatIso` identifies homology at `e.f j` with the homology at `j`, naturally in the complex, by Mathlib's `extendHomologyIso`. `extendHomotopyHomologyNatIso` gives the corresponding natural isomorphism on homotopy categories, again assuming `e.IsRelIff`.

The module docstring also announces degreewise closed forms of the comparison and its naturality in the functor, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedIndexing/Extend.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 14 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
