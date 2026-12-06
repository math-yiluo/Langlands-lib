# Composition of the canonical derived pullbacks

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y and g : Y ⟶ Z be morphisms of ringed spaces (`RingedSpace.{u, u}`). The file instantiates the conditional composition formula of `Stacks.DerivedPullback.Composition` at the classes of K-flat complexes, so that for the canonical derived pullbacks `derivedPullback` (which exist for every morphism of ringed spaces) the formula L(f ≫ g)^* ≅ Lg^* ⋙ Lf^* holds with no hypothesis, at arbitrary models `HasDerivedCategory` of the three derived categories.

- `isKFlat_pullback`: degreewise pullback along g carries a K-flat complex of 𝒪_Z-modules, read in the homotopy category, to a K-flat complex of 𝒪_Y-modules; this is Tag 06YC, `Stacks.SheafOfModules.KFlatPullback.kFlat_pullback_unconditional`, applied to the underlying complex.
- `isIso_derivedPullbackComparison_app_of_isKFlat`: the comparison of the canonical derived pullback Lf^* with degreewise pullback followed by localization is invertible at every K-flat complex. This is `isIso_app_of_resolving` applied to the K-flat resolutions (`hasResolutions_isKFlat`) and to the fact that pullback inverts quasi-isomorphisms between K-flat complexes (`pullbackInvertsQuasiIso_isKFlat`).
- `derivedPullbackCompComparisonCanonical`: the canonical comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*` given by the universal property of L(f ≫ g)^*.
- `derivedPullbackCompIsoCanonical`: the natural isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` (Tag 0D5S), obtained by feeding the two results above into `derivedPullbackCompIso`; `derivedPullbackCompIsoCanonical_hom` says that its forward map is the canonical comparison.

The module docstring lists a separate statement that the comparison is invertible; in the file this is available only through `derivedPullbackCompIsoCanonical` and `derivedPullbackCompIsoCanonical_hom`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/CompositionUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.DerivedPullback.Composition.isIso_derivedPullbackCompComparisonCanonical`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
