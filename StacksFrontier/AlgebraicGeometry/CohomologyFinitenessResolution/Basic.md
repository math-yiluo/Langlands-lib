# Finite biproducts of module sheaves on a scheme

Module `StacksFrontier.AlgebraicGeometry.CohomologyFinitenessResolution.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, the theorem `hasFiniteBiproducts_modules` states `HasFiniteBiproducts X.Modules`: the category of `𝒪_X`-modules is abelian, so it has finite products, and in a preadditive category a finite product is a biproduct (`HasFiniteBiproducts.of_hasFiniteProducts`). The file makes it a local instance, not a global one. The statement involves neither the field `k` nor a morphism to `Spec k`, and says nothing about cohomology.

The module docstring also announces the descending induction for Tag 02O6 over a field, finite-dimensionality of cohomology for biproducts, powers and coproducts, and its transport along closed immersions; none of these results is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CohomologyFinitenessResolution/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
