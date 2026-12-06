# Products of two flat modules

Module `StacksFrontier.RingTheory.Flat.Prod`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.Flat.stacks_prod` proves that the product X × Y of two flat modules over a commutative ring is flat. Under the isomorphism `TensorProduct.prodRight`, tensoring a submodule inclusion N → P with X × Y is identified with the product of the two injective maps N ⊗ X → P ⊗ X and N ⊗ Y → P ⊗ Y.

The module docstring also announces the converse, that each factor of a flat product is flat; the file does not hold it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/Prod.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Module.Flat.of_prod_left`, `Module.Flat.of_prod_right`, `Module.Flat.prod_iff`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Module.Flat.prod` is `Module.Flat.stacks_prod` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
