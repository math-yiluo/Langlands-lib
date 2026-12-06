# Restriction of supported subsheaves and their quotients

Module `StacksFrontier.AlgebraicGeometry.Modules.SupportedSectionsRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let j : Y ⟶ X be an open immersion, Z ⊆ X, and F an 𝒪_X-module. `mem_supportedSectionsSubmodule_restrict_iff` identifies membership in the supported sections on U ⊆ Y with membership for the corresponding section over j(U) on X, for supporting subsets j⁻¹(Z) and Z respectively; `mem_supportedSectionsSubmodule_restrict_iff'` takes the subset of Y as any set equal to j⁻¹(Z). The open-immersion section and germ comparisons identify the zero tests. An isomorphism of modules also preserves the support condition in both directions (`mem_supportedSectionsSubmodule_iso_iff`).

`supportedSectionsRestrictIso` assembles the section identifications into an isomorphism between the restriction to Y of the subsheaf of F supported in Z and the subsheaf of F|_Y supported in j⁻¹(Z), and `supportedSectionsRestrictIso_hom_ι` gives compatibility with the subsheaf inclusions. Exact restriction and its comparison with pullback then give `pullbackSupportedQuotientIso`: pullback of the quotient of F by its supported subsheaf is isomorphic to the quotient of j^*F by its sections supported in j⁻¹(Z). `supportedQuotientRestrictIso` allows the pullback module to be given by an isomorphic model and the subset of Y by an equation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/SupportedSectionsRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
