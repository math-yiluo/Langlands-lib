# Sections of the sheaf of finite relations

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RelationSheafSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring sheaf `O` on a site `(C,J)` and an `O`-module sheaf `F`, the equivalence `Stacks.Sheaves.RelationSheaf.relationSheafSectionsEquiv` identifies sections of the sheaf of `n`-term relations over `X` with tuples `(aᵢ,sᵢ)` of coefficients in `O(X)` and elements of `F(X)` satisfying `∑ᵢ aᵢ • sᵢ = 0`. Rings and modules have sections in the same universe. The comparison assumes that forgetting commutativity and passing from rings and abelian groups to sets preserve the sheaf condition.

The ambient product section with the given coordinates is built by `ambientMk`; finite-product preservation by evaluation gives the projection formulas and extensionality (`ambient_ext`). The contraction sends this section to the displayed sum (`map_relationContract_ambientMk`), so the sections of the equalizer of the contraction and zero, a subtype of the ambient sections, give the equivalence. The lemmas `relationSheafSectionsEquiv_coeffs` and `relationSheafSectionsEquiv_elts` compute the coordinates. Projection and equalizer inclusion commute with restriction, giving `relationSheafIso`, an isomorphism of presheaves of types from the sheaf of relations to `Stacks.SheafOfModules.relationPresheaf O F n`. The computation rules for `relationSheafIso` listed as main results in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RelationSheafSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 14 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.RelationSheaf.relationIota_app_relationSheafIso_inv_app`, `Stacks.Sheaves.RelationSheaf.relationIota_app_relationSheafSectionsEquiv_symm`, `Stacks.Sheaves.RelationSheaf.relationSheafIso_hom_app_coeffs`, `Stacks.Sheaves.RelationSheaf.relationSheafIso_hom_app_elts`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
