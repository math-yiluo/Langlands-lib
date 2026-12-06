# Epimorphisms under naturally isomorphic functors

Module `StacksFrontier.CategoryTheory.Functor.NatIsoMonoEpi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.NatIso.epi_map_iff`: for a natural isomorphism `e : F ≅ G` of functors `C ⥤ D` and a morphism `f : A ⟶ B`, `F.map f` is an epimorphism if and only if `G.map f` is. Each image equals the other composed before and after with invertible components of e, and a composite of epimorphisms is an epimorphism.

The module docstring also announces the corresponding statement for monomorphisms; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/NatIsoMonoEpi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.NatIso.mono_map_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
