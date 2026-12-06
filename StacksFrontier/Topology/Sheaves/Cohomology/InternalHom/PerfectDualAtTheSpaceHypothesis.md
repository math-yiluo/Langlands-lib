# The dual of a perfect object, with perfectness on the space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.PerfectDualAtTheSpaceHypothesis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space (X, 𝒪_X) (`X : RingedSpace.{u, u}`) and K in D(𝒪_X), `isPerfect_derivedDual_of_isPerfectSpace` (Tag 08DQ, first assertion) proves: if K is perfect in the sense `Stacks.Cohomology.PerfectComplexes.IsPerfect` of Tag 08CM, then so is its dual K^∨ = RSheafHom(K, 𝒪_X) (`derivedDual X.sheaf K`). That notion asks for a complex E representing K and an open cover X = ⋃ Uᵢ such that each restriction E|_{Uᵢ} receives a quasi-isomorphism from a strictly perfect complex of 𝒪_{Uᵢ}-modules.

The proof passes to perfectness on the site of opens (Tag 08G5) by `isPerfect_ringedSite_of_isPerfect`, applies `isPerfect_derivedDual` there, and comes back by `isPerfect_of_ringedSite`. No sheafification hypothesis appears.

The module docstring also announces the bidual isomorphism, the isomorphism M ⊗^L K^∨ ≅ RSheafHom(K, M) and the identification of H⁰(X, M ⊗^L K^∨) with Hom(K, M); none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DQ](https://stacks.math.columbia.edu/tag/08DQ) | `isPerfect_derivedDual_of_isPerfectSpace` | the first assertion with perfectness in the RINGED-SPACE reading of Tag 08CM on both sides, rather than the site reading of Tag 08G5 that `Stacks.SheafOfModules.isPerfect_derivedDual` uses; the two are equivalent by `Stacks.Cohomology.PerfectComplexes.isPerfect_of_ringedSite` and `Stacks.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect` |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualAtTheSpaceHypothesis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.bijective_derivedTensorDualGlobalSectionsMap_of_isPerfectSpace`, `Stacks.SheafOfModules.derivedBidualIsoOfIsPerfectSpace`, `Stacks.SheafOfModules.derivedTensorDualGlobalSectionsAddEquivOfIsPerfectSpace`, `Stacks.SheafOfModules.isIso_derivedBidualMap_of_isPerfectSpace`, `Stacks.SheafOfModules.isIso_derivedTensorDualToSheafHom_of_isPerfectSpace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
