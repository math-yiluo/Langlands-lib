# Affine opens generate a Zariski covering sieve

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.SmallEtaleHigherDirectImageVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open V of a scheme S, `affineOpensPresieve` is the presieve of inclusions W ⟶ V with W an affine open; it is not a sieve, since an open subset of an affine open need not be affine. `generate_affineOpensPresieve_mem` proves that the sieve it generates covers V in the Zariski topology on the opens of S: every point of V has an affine open neighbourhood inside V, the affine opens forming a basis. No quasi-compactness is needed.

The vanishing of higher direct images along S_étale ⟶ S_Zar that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/SmallEtaleHigherDirectImageVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isZero_rightDerived_pushforward_opensToEtale`, `AlgebraicGeometry.mem_smallEtaleAffineObjects_opensToEtale`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
