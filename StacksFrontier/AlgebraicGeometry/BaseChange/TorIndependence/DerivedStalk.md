# Finite limits and additivity of the stalk functor

Module `StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X` and point `x`, the stalk functor `Stacks.ModuleSkyscraper.modulesStalkFunctor X x : X.Modules ⥤ ModuleCat 𝒪_{X,x}` preserves finite limits and is additive (two instances). For finite limits, forget to abelian groups and use that the resulting composite is the underlying presheaf followed by its stalk. The composite preserves finite limits, and the forgetful functor reflects them. Additivity follows from preservation of binary coproducts, hence binary biproducts.

The module docstring also announces the derived stalk functor, K-flatness of stalk complexes and the comparison of the stalk of a derived pullback with derived extension of scalars; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 2 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
