# Section maps in an iterated enlargement

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianEnlargementOfSubcomplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Evaluation at an object `V`, `sectionsComplexFunctor O V`, sends monomorphisms of complexes of presheaf modules to monomorphisms of section complexes (`mono_sectionsComplexFunctor_map`). For stages `γ_n : G_n ⟶ F`, chain maps `p_n` with `p_n ≫ γ_{n+1} = γ_n`, and maps `k_n : G_n ⟶ H` with `k_n ≫ h = γ_n` for a monomorphism `h : H ⟶ F`, `comp_stageMap_eq` gives `p_n ≫ k_{n+1} = k_n` by cancelling `h`; `comp_unionSectionsMap_eq` is the same equality on sections (`stageSectionsMap`, `unionSectionsMap`). `mono_unionSectionsMap`: if each `γ_n` is a monomorphism, the evaluated map `unionSectionsMap k V n` is a monomorphism (here `h` need not be monic).

The module docstring also announces that the sections of the union are the colimit of the sections of the stages, and an identification of each stage with its image in the union; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargementOfSubcomplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.isColimit_sections_of_stages`, `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.monotone_sequenceRangeFamily_unionSectionsMap`, `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.stageSectionsRangeIso`, `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.stageSectionsRangeIso_hom_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
