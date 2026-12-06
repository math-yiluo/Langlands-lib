# Pullback and restriction of modules along open immersions

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.ClosedSupportPerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file collects constructions about sheaves of modules on ringed spaces X, Y whose space, rings and modules share one universe u; derived categories are Mathlib's `HasDerivedCategory.standard`.

- `nestedOpenInclusion U W` is the inclusion into X of an open W of the open subspace U, as the composite of the two morphisms of ringed spaces `ofRestrict`.
- `modulePullbackFiniteFreeIso f n`: for a morphism f : X ⟶ Y of ringed spaces, the pullback f^* of the finite free module 𝒪_Yⁿ is isomorphic to 𝒪_Xⁿ, since both are free on `ULift (Fin n)` and pullback preserves free modules.
- `pullbackOpenRestrictionIso X U`: pullback along the inclusion of the open subspace U is isomorphic to restriction `HigherDirectImage.moduleRestriction X U`, both being left adjoint to pushforward. Hence `pullbackOpen_preservesFiniteColimits`: this pullback preserves finite colimits.
- `derivedRestrictionAlongOpen X U` is the functor induced on derived categories by that pullback, `derivedRestrictionAlongOpenUnit X U` the canonical comparison with the functor on homotopy categories, and the instance `derivedRestrictionAlongOpen_isRightDerived` says that with this unit it is a right derived functor of the pullback with respect to quasi-isomorphisms (an exact functor is its own derived functor).
- `jShriek_preservesFiniteColimits`: for a sheaf of rings O on a space and an open V, extension by zero `jShriek V O` preserves finite colimits, being a left adjoint.

The module docstring announces that Rj_*E is perfect for a perfect E on U whose cohomology has closed support in X (Tag 08DP), and the pullback of strictly perfect complexes (Tag 09U6); neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/ClosedSupportPerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 8 are kept. The 30 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
