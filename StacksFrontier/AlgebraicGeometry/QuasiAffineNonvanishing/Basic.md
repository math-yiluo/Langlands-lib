# Local nonvanishing of sections of invertible modules

Module `StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module over any sheaf of rings on a space, `Stacks.SheafOfModules.sectionsOfTopOfRingSheaf` forms a compatible family by restricting an element over the whole space to every open. `sectionsOfTop` applies this to any module over the structure sheaf of a ringed space. Evaluation over the whole space recovers the element. When the stalk rings are local, the nonvanishing locus depends only on this value (`nonvanishingLocus_sectionsOfTop_eval`) and tests whether the germ escapes the maximal-ideal multiple of the stalk (`mem_nonvanishingLocus_sectionsOfTop_iff`). The corresponding test for a function to define a basic open is that its germ is a unit (`isUnit_ringGerm_iff_mem_basicOpen`).

Over a local ring, `rm ∉ 𝔪M` precisely if r is a unit and `m ∉ 𝔪M` (`smul_notMem_maximalIdeal_smul_top_iff`), by the maximal-ideal property and multiplication by the inverse. An invertible module on a ringed space with local stalks has a local section nonvanishing at any prescribed point (`exists_notMem_maximalIdeal_smul_top_of_isInvertible`): use a local tensor pairing equal to one. The section is only local; quasi-affineness and global generation are not asserted. The module docstring announces the two inclusions of Tag 0F20 on a quasi-affine scheme and the prime-avoidance statements behind them, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiAffineNonvanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 9 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
