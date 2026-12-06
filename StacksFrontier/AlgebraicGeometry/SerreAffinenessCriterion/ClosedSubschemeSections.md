# Lifting a separating function from a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.ClosedSubschemeSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume `H¹(X, 𝓘) = 0` for every quasi-coherent sheaf of ideals `𝓘 ⊆ 𝒪_X`. For every closed subscheme `Z` given by ideal sheaf data, `surjective_appTop_subschemeι` shows that the restriction `Γ(X, 𝒪_X) → Γ(Z, 𝒪_Z)` is surjective: the kernel of `𝒪_X → i_*𝒪_Z` is quasi-coherent, and the long exact sequence of the short exact sequence `0 → 𝓘 → 𝒪_X → i_*𝒪_Z → 0` gives the surjectivity.

On any scheme `Y` covered by two disjoint opens `A` and `B`, `exists_section_eq_one_eq_zero` glues `1` on `A` and `0` on `B` to a global section. For a closed point `x` in an open `U ⊆ X`, `exists_basicOpen_mem_le` applies this to the closed subscheme cut out by the vanishing ideal of `{x} ∪ (X ∖ U)`, lifts the section to some `r ∈ Γ(X, 𝒪_X)`, and obtains `x ∈ X_r ⊆ U`. The hypothesis is only on quasi-coherent ideals, not on arbitrary sheaves.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/ClosedSubschemeSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
