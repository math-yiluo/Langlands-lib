# Ratios of sections are invariant under a module isomorphism

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartGradedVeronese`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `M, N` be invertible on Y, with an isomorphism `e : M^(⊗n) ≅ N^(⊗m)` for natural exponents. For global sections `t, x` of `M^(⊗n)` and an open V on which both t and `e(t)` are nonvanishing, `Stacks.AlgebraicGeometry.ProjChartGradedVeronese.ratioOf_iso` gives `e(x)/e(t) = x/t` as functions on V. Apply e to the defining multiplication identity for `x/t`, then use uniqueness of division by `e(t)` on V.

The module docstring's subject, the Veronese restriction of a graded map `ψ : A → Γ_*(T, L)` and the agreement of the two charts and two glued morphisms it defines, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedVeronese.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 1 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
