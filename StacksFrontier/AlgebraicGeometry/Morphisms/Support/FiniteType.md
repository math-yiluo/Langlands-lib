# Stalks of finite-type module sheaves are finite

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A finite-type module sheaf on a ringed space has finitely generated stalks over the local section rings (`SheafOfModules.finite_stalk`). Choose a finite family that locally generates the sheaf; its germs span the stalk (`span_germ_generators_eq_top`). The proof obtains local preimages of sections from the generating epimorphism, which is locally surjective (`isLocallySurjective_toSheaf_of_epi`), expresses those images as linear combinations of the generators (`free_image_mem_span`), then passes to germs (`germ_mem_span_germ`). The module docstring announces a criterion for a nonzero stalk by its residue-field fibre; the file does not hold it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/FiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.nontrivial_stalk_iff_nontrivial_fibre`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
