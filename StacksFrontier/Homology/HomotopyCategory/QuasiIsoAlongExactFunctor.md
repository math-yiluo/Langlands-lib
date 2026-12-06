# Preserving quasi-isomorphisms in the homotopy category

Module `StacksFrontier.Homology.HomotopyCategory.QuasiIsoAlongExactFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `V`, `W` be preadditive categories with homology, `c` a complex shape and `F : V ⥤ W` an additive functor that preserves homology. `quasiIso_mapHomotopyCategory_map`: if a morphism `f` of `HomotopyCategory V c` is a quasi-isomorphism, so is its image under `F.mapHomotopyCategory c`. The proof replaces `f` by the chosen representative `f.out` of its homotopy class (a morphism of the homotopy category is a quasi-isomorphism exactly when `f.out` is one), along which `F.mapHomotopyCategory c` acts as `F.mapHomologicalComplex c`, and uses that `F` preserves quasi-isomorphisms of complexes.

The module docstring also announces the converse for functors that reflect isomorphisms; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomotopyCategory/QuasiIsoAlongExactFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.inverseImage_quasiIso_mapHomotopyCategory`, `CategoryTheory.Functor.quasiIso_mapHomotopyCategory_map_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
