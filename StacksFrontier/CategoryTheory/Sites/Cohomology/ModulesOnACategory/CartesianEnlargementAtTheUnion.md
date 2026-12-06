# Base change at a countable union of subcomplexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianEnlargementAtTheUnion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a restriction ring map between two commutative section rings, `isIso_sectionsBaseChange_at_union` proves that the derived base-change comparison at a countable increasing union is invertible under the stated stagewise criteria. On cohomology, a kernel element of a stage comparison must die at the next stage, and the image on the target at the next stage must already be covered by the next comparison. The chain is given by monomorphisms `G_n ⟶ F` compatible with the maps of the chain and into the union `H`, with `H ⟶ F` a monomorphism and every section of `H` coming from a stage. The proof applies `Stacks.SubcomplexEnlargement.isIso_comparison_of_stagewise_union`: the section complexes at the union are the sequential colimits of those of the stages, and the cohomology of the derived base change preserves these colimits, so the criteria give injectivity and surjectivity on cohomology of the union comparison. A left-derived extension-of-scalars model is supplied; the result is at the one chosen restriction map. The module docstring cites `isColimit_sections_of_stages`, which the library does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargementAtTheUnion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
