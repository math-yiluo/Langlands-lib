# A conditional comparison for relative pseudo-coherence of the structure sheaf

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentTfae`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RelativeStructureSheafComparison` specifies a comparison for locally finite-type morphisms: relative degree-m pseudo-coherence of the structure sheaf agrees with the corresponding module condition on the rings of sections of every compatible pair of affine opens in source and base.

Assuming that comparison for every integer m, `pseudoCoherent_iff_isModulePseudoCoherent_of_relativeComparison` characterizes pseudo-coherence of a scheme morphism as being locally of finite type with relatively pseudo-coherent structure sheaf. This is the equivalence of conditions (2) and (3) of Stacks 067Y. The proof rewrites with `pseudoCoherent_iff_locallyOfFiniteType_and_relative` and combines the degreewise comparisons; the comparison itself is its hypothesis.

The module docstring also announces the three-condition form of Stacks 067Y under the same hypothesis; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentTfae.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.pseudoCoherent_tfae_of_relativeComparison`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
