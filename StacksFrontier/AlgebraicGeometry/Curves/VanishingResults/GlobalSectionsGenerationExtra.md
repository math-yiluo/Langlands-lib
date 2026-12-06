# When global evaluation surjects onto a quotient

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.GlobalSectionsGenerationExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In Situation Tag 0B5D, let `ω → F → Q → 0` be exact, with first-cohomology duality for `ω` (`FirstCohomologyDuality`) and `dim_k H¹(X, ω) = 1`. Assume that `ω`, `F` and `Q` are quasi-coherent, `F` is of finite type, `Q` has support of dimension at most zero and `dim_k H⁰(X, Q) ≥ 2`, and that every coherent submodule of `F` mapping monomorphically to `Q` is zero. Then `epi_globalSectionsHom_comp_of_isCoherent` proves that `globalSectionsHom F ≫ (F → Q)` is an epimorphism: the global sections of `F` generate `Q` (Tag 0B5F, with the hypothesis on submodules asked of coherent ones only, as in the Stacks Project).

The lemma `isZero_firstCohomology_of_mono_of_supp_dim_le_zero_of_isCoherent` shows `H¹(X, F') = 0` for a coherent submodule `F'` of `F` through which `ω → F` factors and whose map to `Q` is nonzero. The cokernel of `ω → F'` is a coherent submodule of `Q`, so it has support of dimension at most zero and no `H¹`; by duality either `H¹(X, F') = 0` or `F' ≅ ω ⊞ coker(ω → F')`, and in the second case the summand is a coherent submodule of `F` mapping monomorphically to `Q`, hence zero, contradicting the nonzero map.

The theorem applies the lemma to the kernel of `F → Q → C`, where `C` is the cokernel of `globalSectionsHom F ≫ (F → Q)`; its map to `Q` is nonzero by `globalSectionsHom_comp_ne_zero`. Then `F → C` is surjective on `H⁰` but zero there, so `H⁰(X, C) = 0`, and `C`, coherent with support of dimension at most zero, is zero.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/GlobalSectionsGenerationExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
