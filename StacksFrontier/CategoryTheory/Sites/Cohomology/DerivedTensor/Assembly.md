# Assembling the derived tensor from shift coherence and exactness

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Assembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`derivedTensorProductOfExact` builds a term of the structure `DerivedTensorProduct X` for a ringed site X: it packages the derived tensor bifunctor `derivedTensorBifunctor X` together with its natural map to the class of the ordinary total tensor complex. All three comparison isomorphisms of the structure (the two-sided one and the two one-sided ones) are this one map `toTensor`, invertible when either representative is K-flat, so the equations relating them hold by definition and every naturality field is `toTensor_naturality`, rewritten by `HomologicalComplex.mapBifunctorMap_eq_map₂_comp`.

The construction takes two-variable integer-shift coherence and triangulatedness of each fixed-variable functor with the corresponding shift structure as hypotheses; it does not establish those properties. The module docstring also announces the existence of the derived tensor product of Tag 06YU from these exactness hypotheses as a separate statement, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Assembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.nonempty_derivedTensorProduct_of_exact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
