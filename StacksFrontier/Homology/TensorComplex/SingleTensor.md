# Left tensoring with an object in degree zero

Module `StacksFrontier.Homology.TensorComplex.SingleTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Total tensoring on the left by N placed in degree zero is naturally isomorphic to applying N ⊗ − degreewise. The ambient category is preadditive and monoidal, with `MonoidalPreadditive`, a zero object, binary biproducts, tensor additive in both variables, and total tensor complexes for every pair.

In `TotalTensorComplex.SingleTensor`, `singleTensorTermIso` identifies the term in degree i with N ⊗ Dⁱ. The inverse is the inclusion of the (0, i) summand. `singleTensorIso` assembles these isomorphisms into a cochain isomorphism, and `singleTensorIso_naturality` proves naturality in the varying complex D.

The other summands vanish, and the total differential on the contributing summand is the one from D, with sign +1 because the first degree is zero.

[Stacks Project, Tag 0662](https://stacks.math.columbia.edu/tag/0662), [Tag 068F](https://stacks.math.columbia.edu/tag/068F).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TensorComplex/SingleTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
