# A generating family for cartesian derived objects

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianBrownRepresentability`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For supplied derived base change of a presheaf with commutative section rings, a common cardinal bound κ provides nonzero maps from cartesian objects of size at most κ into each nonzero cartesian object and factorizations of maps from bounded objects into countable sums through sums of bounded cartesian objects. The theorem `exists_cardinal_qc_nonzero_map_and_factorization` places those factorizations in the cartesian full subcategory: it transports `exists_cardinal_small_nonzero_map_and_factorization` (Tag 0GYZ, with sums formed in the derived category) along the isomorphism expressing that the inclusion preserves countable sums.

Selecting a family up to isomorphism, indexed by a type in the universe `max u v r w`, by `exists_small_qc_family_of_derivedObjectSize_le` gives `exists_qc_generating_family` (a generating family in the sense of Tag 0GYG). Its members detect nonzero objects by incoming nonzero maps, and any map from a member into a countable sum factors through a countable sum of members mapped into the respective summands. The module docstring also announces parts (2) to (4) of Tag 0GZ0, representability of cohomological functors and existence of exact right adjoints, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianBrownRepresentability.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.exists_isTriangulated_rightAdjoint_of_preservesCoproducts`, `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.exists_isTriangulated_rightAdjoint_qcι`, `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.exists_iso_preadditiveYoneda_of_isHomological`, `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.qcι_preservesColimitsOfShape_discrete`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
