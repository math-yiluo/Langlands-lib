# Comparison isomorphisms for injective resolutions extended to ℤ

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechDerivedComparison.ConnectingMorphism.ExtendedHomologyDelta`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : A ⥤ B be an additive functor between abelian categories, with a derived category of B. For a short complex R of ℕ-indexed cochain complexes in A, `mapExtendShortComplexIso F R` is the isomorphism of short complexes between extending by zero to ℤ and then applying F degreewise, and applying F degreewise and then extending; its components are `derivedMapExtendIso`.

Assume moreover that A has a derived category and enough injectives, and let I be an injective resolution of an object M of A. `derivedPlusResolutionIso F I` identifies RF(M[0]) in D⁺(B), for Mathlib's `rightDerivedFunctorPlus`, with the class in D⁺(B) of the complex F(I) extended to ℤ: it applies RF to the isomorphism M[0] ≅ I and then inverts the unit of RF at I. `resolutionDerivedComparison F I` carries this isomorphism to the unbounded derived category along `DerivedCategory.Plus.ι` and composes it with `DerivedCategory.quotientCompQhIso`; `resolutionDerivedComparison_hom` and `resolutionDerivedComparison_inv` write out its two factors.

The module docstring announces a comparison of connecting morphisms that the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedComparison/ConnectingMorphism/ExtendedHomologyDelta.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 5 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
