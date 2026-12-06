# Compactness of the regular DG module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCompact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring R, with R, A and its modules in one universe `u`, and let Q : K(A) → D(A) be the localization at `quasiIsomorphisms'`. The image Q(A) of the right regular module is compact in the sense of the library's `StacksIsCompactObject.{u}` (`DifferentialGradedModule.isCompactObject_q_regularModule`): for every family (Yᵢ)ᵢ with index type in `u` that has a coproduct, the canonical map ⨁ᵢ Hom_D(A)(Q(A), Yᵢ) → Hom_D(A)(Q(A), ∐ᵢ Yᵢ) is bijective.

A DG map A → M is determined by its value at 1 (`hom_ext_toFun_one`), which is a degree-zero cocycle (`toFun_one_mem_grading`, `d_toFun_one`); conversely a degree-zero cocycle x ∈ M defines the map a ↦ xa (`rightMulHom`). Into a direct sum, the value at 1 has finite support and each component is a cocycle. Hence the map is a finite sum of component maps followed by coprojections (`exists_eq_sum_comp_directSumInj`). Localization does not change the Hom out of the regular module (`quasiIsomorphismsQ_map_bijective_regularModule`), and a morphism of K(A) is the class of a DG map; this gives surjectivity of the canonical map. The image in D(A) of a direct sum of DG modules is a direct sum there (Tag 09QI), and the coproduct coordinate projections give injectivity. Essential surjectivity of localization replaces an arbitrary family by images of DG modules.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/RegularModuleCompact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
