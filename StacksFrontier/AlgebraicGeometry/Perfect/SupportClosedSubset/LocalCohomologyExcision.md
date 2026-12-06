# Restriction of modules to an open subscheme

Module `StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.LocalCohomologyExcision`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open subscheme `U` of a scheme `X`, `Stacks.Perfect.LocalCohomologyExcision.restrictFunctor_eq_jStar` proves that the restriction functor of modules `Scheme.Modules.restrictFunctor U.ι` equals, as a functor and not merely up to isomorphism, the restriction functor `ExtensionByZeroModules.jStar` used with extension by zero. Both transport sheaves along the functor sending an open of `U` to its image in `X`; they differ only in the change-of-rings morphism, the identity on one side and the inverse of `appIso` on the other, which for the inclusion of an open subscheme is the identity. The instance `restrictFunctor_preservesFiniteColimits` records that restriction preserves finite colimits, being a left adjoint. The module docstring also announces sheaf local cohomology excision and the results leading to it, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/LocalCohomologyExcision.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 2 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
