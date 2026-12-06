# Internal Hom on the slice site and open subscheme

Module `StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.SheafHomSchemeOpenComplexModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open U of a scheme S, `Stacks.SheafOfModules.sheafHomComplexSchemeOpenIso` transports the internal Hom complex of two complexes of modules on the slice site over U to the internal Hom complex on the open subscheme. `Stacks.SheafOfModules.derivedSheafHomSchemeOpenIso` gives the corresponding isomorphism on derived objects, with derived categories at the local instance `HasDerivedCategory.standard`. Both specialize the transport across a ringed-site equivalence to the equivalence of opens and its invertible structure map.

With sheafification on the original and slice sites and slice restriction preserving finite limits and colimits, `Stacks.SheafOfModules.derivedSheafHomSchemeRestrictionIso` identifies R𝓗om_{𝒪_S}(K, L)|_U with R𝓗om_{𝒪_U}(K|_U, L|_U) on the ringed site of `U.toScheme`. It first compares restriction along the open immersion with restriction to the slice, then transports the internal Hom to the open-subscheme model and substitutes the restriction comparisons in both variables. The module docstring also lists the naturality of the chain-level transport, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/SheafHomSchemeOpenComplexModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.sheafHomComplexSchemeOpenIso_natural`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
