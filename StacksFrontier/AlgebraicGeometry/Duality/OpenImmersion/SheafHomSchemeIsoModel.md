# Derived internal Hom under a scheme isomorphism

Module `StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.SheafHomSchemeIsoModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes g : A ⟶ B with `[IsIso g]` and K, L in D(𝒪_B), with derived categories at the local instance `HasDerivedCategory.standard`, `Stacks.SheafOfModules.derivedSheafHomSchemeIsoIso` identifies the restriction of R𝓗om_{𝒪_B}(K, L) along g with R𝓗om_{𝒪_A}(K|_A, L|_A). The image functors of g and g⁻¹ give the equivalence `Stacks.SheafOfModules.schemeIsoOpensEquivalence` of the sites of opens, both continuous by the instances `schemeIsoFunctorIsContinuous` and `schemeIsoInverseIsContinuous`. The components of the structure map `Stacks.SheafOfModules.schemeIsoPhi` are inverses of the section-ring isomorphisms; hence the structure map is invertible (`Stacks.SheafOfModules.isIso_schemeIsoPhi`). The induced functor on module sheaves is restriction along g, so transport of derived internal Hom across the ringed-site equivalence applies.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/SheafHomSchemeIsoModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.pushforward_schemeIsoPhi`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
