# Quasi-isomorphisms between complexes of acyclic objects

Module `StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.AcyclicQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `T : D ⥤ E` be additive and preserve finite limits, with both categories abelian and equipped with derived categories, and `D` having enough injectives. The lemma `rightAcyclic_iff_isZero` identifies `T.stacksRightAcyclic A` with vanishing of all positive right derived functors at `A`. Right acyclicity is stable under isomorphism (`rightAcyclic_of_iso`). By `exists_mono_rightAcyclic`, every object of `D` embeds in a right acyclic object, its injective hull, because injectives are right acyclic; this result does not need left exactness of `T`. In a short exact sequence with the first two terms right acyclic, `rightAcyclic_shortExact` gives right acyclicity of the quotient and short exactness after applying `T`.

`quasiIso_map` sends a quasi-isomorphism of natural-number-indexed cochain complexes to a quasi-isomorphism under termwise application of `T`, provided all terms of both complexes are `T`-acyclic. To apply the criterion of Tag 05T8, the proof extends the complexes by zero to integer indexing. `rightAcyclic_extend_X` verifies that all extended terms remain acyclic: they are either original terms up to isomorphism or zero. The comparison between applying `T` before and after extension gives the required result back in natural-number indexing. `isIso_homologyMap_map` states the induced isomorphism on homology in any degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineMorphismCohomology/AcyclicQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
