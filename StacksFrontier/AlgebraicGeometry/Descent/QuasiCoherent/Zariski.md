# Detection of quasi-coherence on a Zariski covering family

Module `StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.Zariski`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion g : Z ⟶ S, `isQuasicoherent_restrict_opensRange_ι` transfers quasi-coherence of the restriction of a fixed module M to Z into quasi-coherence of its restriction to the open image g(Z). It uses the isomorphism Z ≅ g(Z) and the composition comparison for restrictions.

If the images of a family of open immersions fᵢ : Xᵢ ⟶ S cover S, `isQuasicoherent_of_restrictFunctor_zariski` deduces quasi-coherence of M from quasi-coherence of each restriction. It applies the open-image comparison and then locality of quasi-coherence on the resulting open cover. The theorem tests a pre-existing M; it does not construct a module from descent data.

The module docstring announces separatedness, faithfulness and effectivity reductions for Zariski descent of modules; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/Zariski.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 2 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
