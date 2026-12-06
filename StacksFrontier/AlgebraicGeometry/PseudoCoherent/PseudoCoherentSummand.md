# Pseudo-coherence of bounded-above direct summands

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentSummand`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isPseudoCoherentFrom_of_biprod_of_isZero_homology_gt` gives degree-m pseudo-coherence of both summands of a biproduct in the derived category of module sheaves on a ringed space, assuming the biproduct is m-pseudo-coherent and its cohomology vanishes above a bound. Vanishing of the cohomology of the sum implies vanishing of each summand in the same degree (`isZero_homology_of_isZero_homology_biprod`). Starting above the bound, the two summands are pseudo-coherent in those degrees by vanishing, and Stacks 08CD part (1), applied to the split triangle `A ⟶ A ⊞ B ⟶ B ⟶ A⟦1⟧` and its braided counterpart, descends to m.

The module docstring states and announces the general result without the bound, that both summands of an m-pseudo-coherent biproduct are m-pseudo-coherent (Stacks 08CE at a fixed degree); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentSummand.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_biprod`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
