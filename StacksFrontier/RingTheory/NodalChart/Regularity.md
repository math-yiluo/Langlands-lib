# Generators of maximal ideals under a surjection

Module `StacksFrontier.RingTheory.NodalChart.Regularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a surjection of local rings with Noetherian source and kernel contained in the square of the source maximal ideal, `Stacks.spanFinrank_maximalIdeal_le_of_ker_le_sq` bounds the minimal number of generators of the source maximal ideal by that of the target maximal ideal. Lifting a minimal generating set of the target gives an ideal `N` with `𝔪 ≤ N + 𝔪²`, and Nakayama's lemma (the private `nakayama_maximalIdeal_le`) gives `𝔪 = N`. The module docstring announces the regularity of the nodal model `R[x, y]/(xy − πⁿ)` exactly for `n ≤ 1` and a criterion for hypersurfaces; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/NodalChart/Regularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 2 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
