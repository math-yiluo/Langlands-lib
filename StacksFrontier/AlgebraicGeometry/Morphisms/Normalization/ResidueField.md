# Normality of integral closure inside a field

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The integral closure of a commutative ring in a field is a normal ring (`isNormalRing_integralClosure_of_field`). It is a domain and integrally closed, the latter by integral closedness in the ambient field. The same conclusion holds if every element of the ambient ring is zero or a unit (`isNormalRing_integralClosure_of_isUnit_or_eq_zero`): in the nontrivial case this is a field, and for the zero ring the local normality condition is vacuous.

The module docstring describes the normalization of a scheme in the spectrum of a residue field, its scheme-theoretic image and its normality; none of those results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/ResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 2 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
