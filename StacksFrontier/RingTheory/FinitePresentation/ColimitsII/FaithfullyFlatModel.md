# Finding a flat stage in a finite-type model system

Module `StacksFrontier.RingTheory.FinitePresentation.ColimitsII.FaithfullyFlatModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.FiniteTypeSystem.exists_flat_stage_self` concerns the system of `StacksFrontier.RingTheory.FinitePresentation.FiniteTypeSystem`. Let `B` be an `A`-algebra (both in one universe), `R₀` a subring of `A` of finite type over `ℤ`, and `S₀` a finite-type `R₀`-algebra with `B = A ⊗[R₀] S₀` (`Algebra.IsPushout`). If `B` is flat over `A`, then for some stage `i`, a finitely generated `ℤ`-subalgebra `A_i` of `A` containing `R₀`, the ring `A_i ⊗[R₀] S₀` is flat over `A_i`. The proof applies `exists_flat_stage` with target `B` and `P = S₀`: its hypothesis, flatness over `A` of `B_q ⊗[S₀] S₀` for every prime `q` of `B`, holds because `B_q` is flat over `B` and `M ⊗[S₀] S₀ ≅ M`.

The module docstring announces Stacks Lemma 034Y (faithfully flat models of finitely presented faithfully flat maps) and the results leading to it; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FinitePresentation/ColimitsII/FaithfullyFlatModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Algebra.FiniteTypeSystem.algebraMap_base_ring_comp`, `Algebra.FiniteTypeSystem.exists_faithfullyFlat_stage`, `Algebra.exists_faithfullyFlat_finitePresentation_model`, `Algebra.exists_faithfullyFlat_finitePresentation_model_int`, `PrimeSpectrum.mem_range_comap_of_isPushout`.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
