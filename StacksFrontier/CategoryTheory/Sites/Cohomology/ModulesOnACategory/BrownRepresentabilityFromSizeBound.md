# A small family of bounded-size cartesian objects

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.BrownRepresentabilityFromSizeBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For prescribed derived base change and a cardinal κ, `exists_small_qc_family_of_derivedObjectSize_le` gives a family of cartesian objects of derived size at most κ, indexed by a type in the universe `max u v r w`, such that every cartesian object of size at most κ is isomorphic to one member. It restricts a corresponding family of objects of the ambient derived category, using invariance of the cartesian condition under isomorphism. The lemma `isZero_qc_iff_isZero_obj` says that an object of the full cartesian subcategory is zero if and only if it is zero in the ambient derived category. The module docstring also announces the representability statement of Tag 0GZ0(2) from the cardinal bound, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/BrownRepresentabilityFromSizeBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.exists_iso_preadditiveYoneda_of_isHomological_of_sizeBound`, `Stacks.ModulesOnACategory.QuasiCoherentEquivalence.exists_iso_preadditiveYoneda_of_isHomological_of_sizeBound_cofan`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
