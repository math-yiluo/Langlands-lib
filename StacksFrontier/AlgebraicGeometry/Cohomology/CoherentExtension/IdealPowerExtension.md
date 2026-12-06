# Extending morphisms from an open after multiplying by an ideal power

Module `StacksFrontier.AlgebraicGeometry.Cohomology.CoherentExtension.IdealPowerExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be Noetherian, `F` coherent and quasi-coherent, `G` quasi-coherent, and `U ⊆ X` open. Write `I` for the ideal sheaf `closedIdeal` of the reduced closed complement of `U` and `IⁿF` for `idealPowSmul I n F`. The theorem `isIso_restrictFunctor_map_idealPowSmul_ι` (for any quasi-coherent `F`) says that the inclusion `IⁿF → F` becomes an isomorphism after restriction to `U`, since `I` is the unit ideal there. The theorem `exists_idealPowSmul_hom_restrict` extends any map `φ : F|_U → G|_U` to a map `ψ : IⁿF → G` for some `n`, in the sense that the restricted inclusion followed by `φ` equals the restriction of `ψ`. This is the surjectivity half of Tag 01YB, with `U` arbitrary and `I` the vanishing ideal of its complement.

First, `exists_coherent_submodule_extension_of_isNoetherian` (Tag 0FD0) extends `φ` from a coherent `F′` with a monomorphism `F′ → F` that is invertible over `U`. Its cokernel is coherent and supported in the complement, so by Tag 01Y9 (`exists_idealPowerMultiple_eq_bot_iff_supp_subset`) some power of `I` kills it. The inclusion `IⁿF → F` thus maps to zero in the cokernel (the private lemma `idealPowSmul_ι_comp_eq_zero`, checked on affine opens) and factors through `F′`. Compose this factorization with the extension from `F′`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/CoherentExtension/IdealPowerExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
