# Nonvanishing loci of products of homogeneous sections

Module `StacksFrontier.AlgebraicGeometry.SectionProduct.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module M, `mem_nonvanishingLocus_iff_generates` says that x lies in the nonvanishing locus of s exactly when the germ `s_x` generates `M_x`. In a local frame this is the assertion that its coefficient is a unit. The bridge `globalSection` reads a morphism from the tensor unit as a section, and `Γgerm_globalSection_mul` computes the germ of a product by applying the multiplication map to the second germ.

For an invertible L, `nonvanishingLocus_mul` gives `X_st = X_s ∩ X_t` for homogeneous sections of its tensor powers, and `nonvanishingOpen_mul` states it as an equality of open subsets: a factor in the maximal-ideal submodule forces the product to vanish in the fibre, while generators multiply to a generator. Without invertibility, `nonvanishingLocus_mul_subset_right` gives the inclusion in the right factor's locus by linearity of the stalk multiplication map. The identity `of_mul_of` records the same multiplication in the graded direct sum.

The module docstring also announces the graded product computed on the transported ring structure of `⨁_{n ≥ 0} Γ(X, L ^⊗ n)`; that result is not in the file.

## References

Stacks Project, Tag 01CV, Tag 01CY, Tag 01PS, and Tag 0B8M.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionProduct/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 21 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SectionProduct.equiv_symm_mul_of`, `Stacks.SectionProduct.gradedGlobalSectionsEquiv_of`, `Stacks.SectionProduct.gradedGlobalSections_of_mul`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
