# Coextension of scalars on complexes

Module `StacksFrontier.Homology.KInjective.ChangeOfRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring homomorphism `f : R →+* S`, coextension of scalars `Hom_R(S, -)` is additive (`coextendScalars_additive`): it is a right adjoint of restriction of scalars, so it preserves limits, in particular binary products. The file applies this functor termwise to define coextension of cochain complexes (`coextendComplex`), with differential obtained by applying the functor to the original differential; the module universe is `max v u₂`, above that of `S`.

The module docstring announces three change-of-rings theorems about K-injectivity (restriction along a flat map, detection along an epimorphism of rings, coextension); none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KInjective/ChangeOfRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `coextendComplex_obj_X`, `coextend_isKInjective`, `full_restrictScalars_of_isEpi`, `isKInjective_of_restrictScalars_of_isEpi`, `isKInjective_restrictScalars_of_flat`, `linearMap_map_smul_of_isEpi`, `restrictScalars_acyclic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
