# Inverse image of the structure sheaf as a module over itself

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChange.StructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme X, `unitObj X` is its structure sheaf 𝒪_X viewed as a module over itself, an object of `X.Modules`. For every morphism h : X ⟶ S, `pullbackUnitIso h` identifies h^* 𝒪_S with 𝒪_X; it is `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso` for the morphism of ringed spaces underlying h. The lemmas `pullbackUnitIso_hom` and `pullbackUnitIso_inv` identify both directions with those of that comparison.

The module docstring announces the structure morphism as a morphism of modules and the computation of the base-change morphism of a commutative square at the structure sheaf, with its affine counterpart for Tag 01I9; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChange/StructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 4 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
