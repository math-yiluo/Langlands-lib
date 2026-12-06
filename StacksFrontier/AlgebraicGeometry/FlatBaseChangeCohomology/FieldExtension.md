# Cohomology finrank under field extension

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.FieldExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Spec k be separated and quasi-compact, F a quasi-coherent 𝒪_X-module, and X′ the pullback along Spec k′ → Spec k for a field extension k′/k. `AlgebraicGeometry.finrank_cohomologyOverField_baseChange_field_of_quasiCompact` identifies the `Module.finrank` of Hⁿ(X′,F_{k′}) over k′ with that of Hⁿ(X,F) over k for each natural degree n. `finrank_cohomologyOverField_baseChange_field` gives the proper case. A finite affine cover with affine finite intersections computes cohomology via Čech complexes. The pulled-back cover computes after scalar extension, and flatness lets scalar extension commute with cohomology; extension of scalars preserves the finrank of the resulting vector spaces. The statement is a finrank equality, not a finiteness assertion or a cardinal-rank statement for infinite-dimensional spaces.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/FieldExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
