# Exact windows for pointwise right derived functors

Module `StacksFrontier.Algebra.Homology.DerivedFunctorLongExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F ⟶ G ⟶ H be additive functors A ⥤ B between abelian categories with zero composite, and suppose the sequence is short exact on every injective object. The category A has injective resolutions. Objectwise application gives `NatTrans.appShortComplex`; applying the natural transformations to each term of a complex gives `NatTrans.mapHomologicalComplexShortComplex`. The latter is short exact when it is short exact on each term.

For an injective resolution P of X, apply this to its complex and transport the homology connecting morphism through the identifications with the right derived functors. This gives `InjectiveResolution.rightDerivedDelta` from RⁿH(X) to Rⁿ⁺¹F(X). Comparison maps of resolutions yield naturality, giving `rightDerivedDelta` as a natural transformation using the chosen resolutions.

The theorem `exact_rightDerived_composableArrows₅` proves exactness of each six-term window from RⁿF(X) to Rⁿ⁺¹H(X), with the connecting map computed using P. The theorem `mono_rightDerived_zero_app` proves injectivity at the initial R⁰F(X) ⟶ R⁰G(X).

The module docstring announces a bundled long exact sequence and a distinguished triangle construction. The results here are the connecting transformation and pointwise exactness statements, not a triangle of total derived functors.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedFunctorLongExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 23 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.NatTrans.shortExact_mapCochainComplex`, `CategoryTheory.longExact_rightDerived_of_shortExact_on_injectives`, `CategoryTheory.triangleOfInjectiveCochainComplex`, `CategoryTheory.triangleOfInjectiveCochainComplex_distinguished`, `CategoryTheory.triangleOfInjectiveCochainComplexδ_naturality`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
