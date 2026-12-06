# Units of restrictions of the derived adjunction

Module `StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.DerivedRestrictUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let j : X ⟶ Y be an open immersion, with D(𝒪_X) and D(𝒪_Y) at any models `HasDerivedCategory.{w}`, and let A ⊂ D(𝒪_Y), B ⊂ D(𝒪_X) be full subcategories preserved in the respective directions by restriction and derived pushforward. `Stacks.Duality.OpenImmersion.isIso_liftDerivedRestrictPushforwardAdjunction_unit_app_iff` says that at E in A the lifted adjunction unit is invertible exactly when the ambient unit is invertible at the underlying E. The inclusion carries one unit to the other and reflects isomorphisms. The result assumes no support condition and does not itself prove either unit invertible. Separately, `Stacks.SmallDerivedCategory.mapHomotopyCategoryIdIso` identifies the functor induced by the identity on a preadditive category with the identity on its cochain homotopy category by descent to the homotopy quotient. The module docstring also announces the identification of the descended unit of Tag 08DF with the unit of the derived adjunction and Tag 08DF part (1) for open subschemes, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 2 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
