# Countable enlargement of subcomplexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianEnlargement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A `ComplexSubmodule` of a complex `F` of `O`-modules is a degreewise family of submodules closed under the differentials; `ComplexSubmodule.toComplex` realizes it as a complex with a monomorphism `ComplexSubmodule.ι` into `F`. For a chain `G_0 ⟶ G_1 ⟶ ⋯` of complexes with compatible maps to `F`, `exists_union_of_chain` takes the degreewise sectionwise supremum of their image submodules: a subcomplex of `F`, included by a monomorphism, through which every map `G_n ⟶ F` factors. Every section of the union comes from a stage. If the stages all have at most `Λ` sections, `Λ` infinite, the union has at most `Λ` sections too.

`exists_union_of_iterated_enlargement` assumes that every `BoundedSubcomplex` of `F` (at most `Λ` sections, `Λ` infinite) has an `Enlargement` with a given property `P`, again with at most `Λ` sections. Starting from a subcomplex `S` with at most `Λ` sections, it iterates the step and takes the union, with `P` holding for each consecutive pair of stages. In `exists_iterated_enlargement_containing_sections` the enlargement at each stage is required to capture prescribed families of sections of the ambient complex. For `Λ ≥ max ℵ₀ κ`, with `κ` depending only on `O`, and assuming the prescribed families respect the bound, the union still respects it. No cartesian condition is imposed yet.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
