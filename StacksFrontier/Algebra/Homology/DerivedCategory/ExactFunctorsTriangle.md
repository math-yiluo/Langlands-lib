# Transformations of exact functors on derived categories

Module `StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorsTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For abelian categories A and B with chosen derived categories, let F, G : A ⥤ B be additive functors preserving finite limits and finite colimits. `CategoryTheory.derivedNatTrans` sends a natural transformation α : F ⟶ G to a natural transformation between their induced functors on derived categories. The construction applies α degreewise to cochain complexes, composes with the target localization, and descends the transformation along the source localization at quasi-isomorphisms. The distinguished triangle described in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/ExactFunctorsTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.derivedNatTrans_app`, `CategoryTheory.derivedNatTrans_app_Q`, `CategoryTheory.derivedNatTrans_app_of_iso`, `DerivedCategory.exists_distTriang_of_natTrans_shortExact_toId`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
