# Comparing twisted and untwisted sections on two closed points

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemTwoPointsSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be proper over a field k, L invertible, and Z the subscheme cut out by an ideal sheaf whose support is `{x, x′}` for closed points `x, x′`. For any integer n, `Stacks.SectionsVanishingOnSubscheme.finrank_subschemeSections_eq_finrank_globalSections_of_coe_support_eq_pair` gives equality of the k-dimensions of global sections of `L^(⊗n)|_Z` and `𝒪_Z`.

The subscheme is finite over the field and therefore discrete. On a discrete scheme an invertible module is trivial by gluing trivializations over the disjoint open points, and the isomorphism identifies the dimensions via degree-zero cohomology. Reducedness, distinctness of the two points and algebraic closedness are not assumed; the dimension is not asserted to equal two.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/VanishingSystemTwoPointsSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
