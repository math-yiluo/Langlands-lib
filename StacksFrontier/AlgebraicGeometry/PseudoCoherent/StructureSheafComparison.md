# Pseudo-coherent morphisms and their relative structure sheaves

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StructureSheafComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally finite-type morphism X → S, `relativeStructureSheafComparison` proves that relative degree-m pseudo-coherence of the structure sheaf is equivalent to the corresponding relative module condition on the rings of sections of each compatible affine pair in source and base. The proof compares the geometric and algebraic tests on an affine pair, extends principal-open tests by localization, and descends the resulting property from covers. The algebraic step is `forall_sectionsRelativelyPseudoCoherentFrom_of_exists_cover`: if the ring condition `SectionsRelativelyPseudoCoherentFrom` holds on some affine open cover of S and affine open covers of the inverse images, it holds at every compatible affine pair, by moving to standard opens (Tags 0679, 067D) and gluing over a finite standard cover (Tag 067E). With it, `affinePairComparison_structureSheaf` gives Tag 09UJ for 𝒪_X in degree zero only, not for an arbitrary object of the derived category. The derived categories are those of `HasDerivedCategory.standard`, made a local instance.

Combining the comparison in every degree, `pseudoCoherent_iff_isModulePseudoCoherent` shows that a scheme morphism is pseudo-coherent exactly when it is locally of finite type and its structure sheaf is pseudo-coherent relative to the base: the equivalence of conditions (2) and (3) of Tag 067Y. The module docstring also announces the full three-condition form of Tag 067Y; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.2 | `pseudoCoherent_iff_isModulePseudoCoherent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/StructureSheafComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.pseudoCoherent_tfae_three`, `AlgebraicGeometry.sectionsRelativelyPseudoCoherentFrom_congr_source`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
