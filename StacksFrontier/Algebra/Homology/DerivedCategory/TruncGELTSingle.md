# Cohomology of lower truncation and of bounded below stalks

Module `StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the derived category of an abelian category, `isIso_homologyMap_truncGEπ_app` proves that X → τ≥ᶜX induces an isomorphism on Hⁱ when c ≤ i. The long exact sequence of the truncation triangle gives this because the discarded part has zero cohomology in degrees i and i+1. On the bounded below derived category, `Plus.stacksSingleFunctorCompHomologyFunctorIso` identifies the degree-q cohomology of a stalk in degree q with the original object, by restricting the unbounded comparison. The natural isomorphism τ≥q τ<q+1 ≅ H^q(−)[−q] and the other comparisons that the module docstring describes are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/TruncGELTSingle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 3 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso` is `DerivedCategory.Plus.stacksSingleFunctorCompHomologyFunctorIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
