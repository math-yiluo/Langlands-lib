# Shift coherence and separate exactness of derived tensor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorCommShiftTwo`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site, `derivedTensorBifunctor_commShift₂Int` equips the derived tensor with coherent commutation isomorphisms for integer shifts in both factors. Interchanging shifts by p and q contributes the sign (−1)^(pq). The structure comes from the signed total tensor complex by descent through the K-flat localization in the first factor and the ordinary derived localization in the second.

The instances `derivedTensorBifunctor_isTriangulated_obj` and `derivedTensorBifunctor_isTriangulated_flipObj` show that tensoring with a fixed object in either slot preserves distinguished triangles with precisely the shift structure obtained by descent. Their proof compares the two descents with the fixed-factor totalization functors on homotopy categories. Shift compatibility of the comparison isomorphisms permits transport of the homotopy-level exactness along the corresponding localizations.

The site-object universe is independent of the shared universe of morphisms and sections; the construction assumes sheafification, the local-bijection condition, additivity, existence of the relevant totals, and a derived category. See Tags 079U, 06YU, 06YM and 05R7 for the relevant coherence and exactness results.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BifunctorCommShiftTwo.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
