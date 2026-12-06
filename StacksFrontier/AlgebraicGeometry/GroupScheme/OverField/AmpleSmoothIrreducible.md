# Normality of a smooth scheme over a field

Module `StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any field k and smooth morphism `f : X → Spec k`, X is normal (`AlgebraicGeometry.isNormal_of_smooth_over_field`). The base is normal because a field is integrally closed, and normality passes to the source of a smooth morphism over a normal base. No group structure, irreducibility, quasi-compactness, or algebraic closedness is required. The ample invertible sheaf on an irreducible smooth group scheme and the other results announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/AmpleSmoothIrreducible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.eq_lift_snd_of_fst_mem_range`, `AlgebraicGeometry.eq_of_comp_eq_id_of_apply_eq`, `AlgebraicGeometry.exists_isAmple_of_sections_over_affineSpace`, `AlgebraicGeometry.exists_isAmple_of_smooth_of_irreducibleSpace`, `AlgebraicGeometry.exists_isFiniteLocallyFree_chart`, `AlgebraicGeometry.exists_section_nonvanishingLocus_eq_of_isAffineOpen`, `AlgebraicGeometry.isClosed_singleton_of_isClosed_singleton_image`, `AlgebraicGeometry.leftTranslationAut`, `AlgebraicGeometry.nonvanishingOpen_eq_preimage`, `AlgebraicGeometry.uniqueFactorizationMonoid_stalk_of_smooth`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 7 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
