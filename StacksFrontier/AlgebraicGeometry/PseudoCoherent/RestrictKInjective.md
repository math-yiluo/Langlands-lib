# K-injectivity under restriction to an open subspace

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictKInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a cochain complex of module sheaves on a ringed space is K-injective, then its degreewise restriction to any open subspace is K-injective (`isKInjective_restrictComplex`). The proof applies `ExtensionByZeroModules.isKInjective_jStar` (Tag 08BS) directly: degreewise restriction is, by definition, the restriction functor `jStar` of extension by zero, applied termwise. The module docstring also announces the definitional identification of the two spellings of restriction as a separate result, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictKInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.restrictModules_eq_jStar`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
