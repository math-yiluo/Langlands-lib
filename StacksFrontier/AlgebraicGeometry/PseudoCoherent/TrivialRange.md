# Zero terms and zero cohomology

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.TrivialRange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homological complex with homology defined at a given index, if the term at that index is zero then the homology there is zero. The theorem `isZero_homology_of_isZero_X` uses exactness of the short complex at a zero middle term. By `StrictlyPerfect.isStrictlyPerfect_zero`, the zero cochain complex of module sheaves on a ringed space is strictly perfect, since all terms vanish and each is a retract of `𝒪_X ^ 0`.

The module docstring announces results on relative `m`-pseudo-coherence in the trivial range of degrees, and on the comparison of Stacks 09VF and 09UJ, that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/TrivialRange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 3 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
