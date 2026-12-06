# Maps to a stalk from a single-degree object

Module `StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be abelian with a chosen derived category. If X has zero cohomology away from n, `bijective_homologyFunctor_map_comp_singleFunctorCompHomologyFunctorIso` identifies the maps from X to a stalk N in degree n with Hom(Hⁿ(X),N) by taking degree-n cohomology and the stalk identification. Replacing X by the stalk of Hⁿ(X) reduces the assertion to full faithfulness of the stalk functor, with a cohomology automorphism accounting for the chosen replacement. The map being proved bijective is the canonical cohomology map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/SingleDegreeExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
