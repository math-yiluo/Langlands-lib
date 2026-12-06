# Affine-cover induction for relative approximation

Module `StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.Induction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsCofinal` asks for cofinality of the reindexing map of a finite-type approximation. When U = ⊤, `ofEqTop` gives the approximation directly from the supplied limiting diagram, with cofinality by `isCofinal_ofEqTop`. `IsOneAffineOpenStep` asserts existence of a cofinal approximation for a quasi-compact quasi-separated scheme that is the union of a quasi-compact open and a single affine open, from a finite-type inverse system with affine transitions limiting to the former.

Given that assertion and a quasi-compact quasi-separated scheme S, `exists_of_isOneAffineOpenStep` proves existence of a relative approximation from such a system on any quasi-compact open U ⊆ S. Choose a finite family of affine opens that together with U covers S; successive unions are quasi-compact and the affine opens remain affine when viewed inside those unions. Apply the step over each union and compose the approximations. The single-affine assertion is a hypothesis, not proved by this induction. The definition choosing such an approximation, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/Induction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 16 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.FiniteTypeApproximation.ofIsOneAffineOpenStep`, `AlgebraicGeometry.Scheme.Opens.topIso_hom_eq_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
