# Comparison of the two maps on internal Hom complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomMapComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For g : K' ⟶ K and f : L ⟶ L' of complexes of modules on a ringed site X with all universes equal (`RingedSite.{u, u, u}`, modules in universe u, with `HasWeakSheafify` for abelian groups), `homMap_eq_sheafHomComplexMap` equates `homMap`, the map constructed by cochain conjugation, with `sheafHomComplexMap`, the map of the bundled internal Hom construction. Both act on local homogeneous components by precomposition with g and postcomposition with f; the local formula determines the map by extensionality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomMapComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
