# Relative dimension along a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion `i : Z ⟶ X` and `z ∈ Z`, the induced residue-field map `κ(i(z)) → κ(z)` is bijective (`Stacks.Chow.bijective_residueFieldMap_of_isClosedImmersion`). It is injective as a field homomorphism, and surjectivity follows from that of the stalk map and the residue quotient.

Given a dimension function `δ` on S and `p : X ⟶ S`, the relative dimension at z for `p ∘ i` equals that at `i(z)` for p (`relativeDimension_comp_closedImmersion`), since the residue-field isomorphism preserves transcendence degree over the residue field of the common image in S. The module docstring describes the fundamental cycle of an integral closed subscheme, its multiplicity one and its delta-dimension; none of these results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/GysinConstruction/IntegralComponent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 2 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
