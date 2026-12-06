# Module depth over a local ring

Module `StacksFrontier.RingTheory.Depth.UnqualifiedDepth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`moduleDepth_eq_depth` says that for a nonzero finite module X over a commutative local ring R with maximal ideal 𝔪, `moduleDepth R X` equals `Module.stacksDepth R 𝔪 X`, the depth along 𝔪. By Nakayama's lemma 𝔪X ≠ X, so the case 𝔪X = X of `Module.stacksDepth` does not occur and both sides are the same supremum of lengths of X-regular lists in 𝔪. Without the hypotheses the two can differ: for X = 0 the left side is 0 and the right side is ∞.

The module docstring also announces the corresponding statement for the ring itself, which is not in the file, and describes `moduleDepth` as defined by cases, which it is not.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Depth/UnqualifiedDepth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `ringDepth_eq_depth_maximalIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
