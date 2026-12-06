# Short exactness from a cokernel identification

Module `StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category, let f : A → B be monic and g : B → D. If an isomorphism from the cokernel of f to D carries the cokernel projection to g, `shortExact_of_cokernelIso` proves that f and g form a short exact sequence. The cokernel condition supplies f ≫ g = 0, and the short exactness of the monomorphism and its cokernel projection transfers along the isomorphism.

The file supplies this categorical lemma, not the regular-section sequence mentioned in the module docstring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.shortExact_of_isRegularSection_of_cokernelIso`, `AlgebraicGeometry.Scheme.Modules.shortExact_of_mono_of_cokernelIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
