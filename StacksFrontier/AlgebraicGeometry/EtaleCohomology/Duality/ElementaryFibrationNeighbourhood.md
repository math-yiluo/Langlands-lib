# The pointwise elementary-fibration property

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, `Stacks.EtaleCohomology.ExistsElementaryFibrationNeighbourhood` is a proposition. For every irreducible X with structure morphism `p : X → Spec k` smooth of relative dimension `d ≥ 1`, and every closed point x of X, it requires an open U containing x and an elementary fibration `f : U → S`. The target is affine, irreducible and smooth of relative dimension `d − 1` over k. Its structure morphism q satisfies `q ∘ f = p|_U`.

This is a definition, not an existence theorem, and k is any field: the algebraic closedness that the module docstring assumes is not part of it. The implication to the dense form of elementary fibrations that the module docstring announces is not in this file.

Reference: SGA 4, Tome 3, Exposé XI, Proposition 3.3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/Duality/ElementaryFibrationNeighbourhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.EtaleCohomology.existsDenseElementaryFibration_of_neighbourhood`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
