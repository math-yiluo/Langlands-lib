# Powers of a section with the same nonvanishing locus

Module `StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.Powers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be an invertible module on a scheme and s a homogeneous section in its tensor power of degree n. `exists_pow_succ` gives a section of degree n(k+1) with exactly the same nonvanishing locus for any k ≥ 0. It inducts by multiplication by s, since the product locus is the intersection, and `nvLocus_comp_eqToHom` preserves the locus under equal-degree identifications. If n divides a positive degree m, `exists_pow_of_dvd` gives the same result in degree m, using the positive quotient m/n in the divisible case. The common-degree statement for two sections announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleAffineAvoidance/Powers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmpleAffineAvoidance.exists_common_degree`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
