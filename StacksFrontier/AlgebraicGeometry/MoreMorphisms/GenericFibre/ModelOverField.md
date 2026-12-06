# Local finite type for spectra of finite-type algebras

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ModelOverField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type algebra B over a commutative ring A, `AlgebraicGeometry.locallyOfFiniteType_specMap_algebraMap` gives local finite type of Spec B → Spec A, by the affine ring-map criterion. `locallyOfFiniteType_specMap_mvPolynomialQuotient` specializes this to a quotient of the polynomial algebra in finitely many variables over A. No field hypothesis is needed.

The module docstring also announces Tag 0552 over a field base, with the hypothesis on the generic point discharged; the file does not contain that result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ModelOverField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_nonempty_open_iso_spec_of_isFractionRing_of_field`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
