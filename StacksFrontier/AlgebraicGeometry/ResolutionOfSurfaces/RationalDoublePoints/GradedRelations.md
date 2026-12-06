# Evaluating homogeneous polynomials in ideal powers

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.GradedRelations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal J of a commutative ring, `prod_pow_mem_pow`: a product of powers of elements of J lies in the power of J indexed by the sum of the exponents. Therefore evaluation of a homogeneous degree-n polynomial on elements of J lands in Jⁿ (`aeval_mem_pow`), and in Jʳ⁺ⁿ if every coefficient belongs to Jʳ (`aeval_mem_pow_add`).

The module docstring announces the homogeneous ideal of relations among generators of a maximal ideal, its Hilbert function and superficiality of a good coordinate; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/GradedRelations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 3 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
