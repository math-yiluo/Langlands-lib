# Algebraic tests for generation by global sections

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingTwistGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an exact sequence `W → F → Q → 0`, `epi_comp_cokernelπ_of_epi_comp` says that if a morphism `G → F` maps epimorphically onto `Q`, then `W` maps epimorphically to the cokernel of `G → F`. The support of a submodule lies in that of the ambient module (`supp_subset_of_mono`), and `topologicalKrullDim_supp_le_of_supp_subset` bounds the dimension of a support by that of any support containing it.

The stalk theorem `subsingleton_modulesStalk_of_epi_of_range_le_maximalIdeal_smul` gives a Nakayama test: if `W → F → C` is epic, `C` is of finite type, and the image of `W_x → F_x` lies in `𝔪_x F_x`, then `C_x = 0`. Finally, `nonempty_generatingSections_of_epi_globalSectionsHom` packages all global sections as a generating family when their evaluation morphism is epic. The module docstring's global generation of `ω ⊗ ℒ` for an invertible `ℒ` of degree at least two (Tag 0B5H), and the vanishing-section data and Tag 0B5F steps behind it, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingTwistGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 5 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
