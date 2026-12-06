# An affine spanning section is nonvanishing

Module `StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.SpanNonvanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be an invertible module on a scheme X, `U ⊆ X` an affine open and `t ∈ Γ(U, L)` a section spanning `Γ(U, L)` over `Γ(U, 𝒪_X)`. For every `y ∈ U`, `notMem_maximalSmul_germ_of_span_eq_top` proves that the germ `t_y` lies outside `𝔪_y L_y`, where `𝔪_y` is the maximal ideal of `𝒪_(X, y)`.

The spanning hypothesis makes the scalar multiplication map `c ↦ ct` on sections surjective. On the affine open this implies all germs at y are multiples of `t_y`. Membership of `t_y` in `𝔪_y L_y` would force `𝔪_y L_y = L_y`, which is impossible for the stalk of an invertible module over its local ring. Affineness is required for the passage from spanning sections to spanning stalks.

The module docstring also announces the same statement as membership of the nonvanishing locus, and its converse; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveBundleConormal/SpanNonvanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveBundleConormal.exists_eq_smul_res_of_subset_nonvanishingLocusOn`, `Stacks.ProjectiveBundleConormal.mem_nonvanishingLocusOn_of_span_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
