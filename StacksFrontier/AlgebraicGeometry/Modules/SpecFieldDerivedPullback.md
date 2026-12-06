# Homology under exact functors and derived pullback

Module `StacksFrontier.AlgebraicGeometry.Modules.SpecFieldDerivedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor F : C ⥤ D of abelian categories with derived categories, preserving finite limits and colimits, `derivedHomologyMapIso` identifies F(Hⁱ(E)) with Hⁱ(`F.mapDerivedCategory`(E)) for every derived object E. Choosing a representing complex reduces the comparison to preservation of short-complex homology, then one transfers along the localization.

For a ringed-space map f : X ⟶ Y whose module pullback preserves finite limits and colimits, `derivedPullbackMapDerivedIso` compares its supplied left derived functor with degreewise pullback on the derived categories. Exactness makes degreewise pullback preserve quasi-isomorphisms, and uniqueness of the left derived functor identifies the two constructions. No point-spectrum or field hypothesis enters these comparisons. The exactness of pullback along a morphism of spectra of fields and the invariance of the dimension of homology, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/SpecFieldDerivedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SpecField.finrank_derivedPullback`, `AlgebraicGeometry.SpecField.hasLeftDerivedFunctor_pullbackOnHomotopy_SpecMap`, `AlgebraicGeometry.SpecField.preservesFiniteColimits_modulePullback_SpecMap`, `AlgebraicGeometry.SpecField.preservesFiniteLimits_modulePullback_SpecMap`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
