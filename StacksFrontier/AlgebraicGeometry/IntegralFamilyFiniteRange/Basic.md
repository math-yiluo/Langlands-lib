# Quasi-compactness and quasi-separatedness of finite-type schemes

Module `StacksFrontier.AlgebraicGeometry.IntegralFamilyFiniteRange.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`compactSpace_and_quasiSeparatedSpace_of_finiteType`: if the morphism from a scheme T to the terminal scheme is locally of finite type and quasi-compact, then T is quasi-compact and quasi-separated. The terminal scheme is identified with the spectrum of ℤ (in its universe-lifted form), which is affine and Noetherian. T is then locally Noetherian, being locally of finite type over a locally Noetherian scheme, hence quasi-separated, and quasi-compactness of the structure morphism over the quasi-compact terminal scheme makes T quasi-compact.

The finiteness of the image of a morphism Spec A ⟶ T for A integral over a field, and the other results that the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IntegralFamilyFiniteRange/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.IntegralFamilyFiniteRange.finiteSubalgebraCocone`, `Stacks.IntegralFamilyFiniteRange.finiteSubalgebraCocone_isColimit`, `Stacks.IntegralFamilyFiniteRange.finiteSubalgebraDiagram`, `Stacks.IntegralFamilyFiniteRange.finite_range_of_integral_of_finiteType`, `Stacks.IntegralFamilyFiniteRange.finite_range_of_integral_of_locallyOfFinitePresentation`, `Stacks.IntegralFamilyFiniteRange.finite_spec_adjoin_finset`, `Stacks.IntegralFamilyFiniteRange.locallyOfFinitePresentation_of_finiteType`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
