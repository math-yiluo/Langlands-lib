# Residue fields when the fibre map is an isomorphism

Module `StacksFrontier.AlgebraicGeometry.Etale.GeometricallyIrreducibleFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S and x ∈ X. If the canonical fibre morphism X_{f(x)} → Spec κ(f(x)) is an isomorphism, `AlgebraicGeometry.isIso_residueFieldMap_of_isIso_fiberToSpecResidueField` makes κ(f(x)) → κ(x) an isomorphism. The two factorizations of the fibre square give the same composite of residue-field maps at the point of the fibre above x. The fibre inclusion and the residue-field spectrum map are preimmersions, hence each induces an isomorphism on residue fields. Cancellation gives the result. No étaleness or separatedness of f is assumed.

The results on étale separated morphisms with geometrically irreducible fibres that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Etale/GeometricallyIrreducibleFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.injective_of_etale_of_isSeparated_of_geometricallyIrreducible`, `AlgebraicGeometry.isIso_fiberToSpecResidueField_of_etale_of_isSeparated`, `AlgebraicGeometry.isIso_of_etale_of_isSeparated_of_geometricallyIrreducible`, `AlgebraicGeometry.isIso_of_etale_of_isSeparated_of_subsingleton`, `AlgebraicGeometry.isIso_of_smoothOfRelativeDimension_zero_of_geometricallyIntegral_fibers`, `AlgebraicGeometry.isIso_residueFieldMap_of_etale_of_isSeparated_of_geometricallyIrreducible`, `AlgebraicGeometry.isPurelyInseparable_of_bijective`, `AlgebraicGeometry.subsingleton_fiber_of_etale_of_isSeparated`, `AlgebraicGeometry.universallyInjective_of_etale_of_isSeparated_of_geometricallyIrreducible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
