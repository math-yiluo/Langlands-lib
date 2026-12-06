# Elementary fibration neighbourhoods from good sections

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhoodOfGoodSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, `Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood_of_goodSections` assumes `GoodNeighbourhood.ExistsGoodSections k` and `GoodNeighbourhood.IncidenceFromGoodSections k`. Given a smooth morphism `X → Spec k` of relative dimension `d ≥ 1` with X irreducible and a closed point x, it gives an open neighbourhood U containing x with an elementary fibration `U → S` over k; S is affine, irreducible and smooth of relative dimension `d − 1`.

The conclusion is the proposition `ExistsElementaryFibrationNeighbourhood k`. The proof applies the imported reduction `AlgebraicGeometry.GoodNeighbourhood.exists_elementaryFibrationNeighbourhood_of_goodSections`, which embeds an affine neighbourhood of x into a normal integral projective scheme, applies the two hypotheses there and transports the fibration back to X. The two construction statements are hypotheses; the theorem does not require an algebraic-closure instance on k in addition to them.

Reference: SGA 4, Tome 3, Exposé XI, Proposition 3.3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/Duality/ElementaryFibrationNeighbourhoodOfGoodSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
