# Transporting a section to the natural tensor-power model

Module `StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.FromAmple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a global section of the integer-power model of L in a nonnegative degree n, `exists_powSections_nvLocus_eq` provides a homogeneous section of the natural-power model with the same nonvanishing locus. Identify the two tensor powers in degree n, then carry the section across the equivalence of global sections. The isomorphism preserves nonvanishing on the fibres. The conclusion supplies the corresponding section; the two consequences of ampleness for finite sets of points announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleFiniteAvoidance/FromAmple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AmpleFiniteAvoidance.exists_nvLocus_containing_finite`, `Stacks.AmpleFiniteAvoidance.exists_nvOpen_containing_finite_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
