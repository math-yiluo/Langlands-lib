# The dual of a perfect object on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.PerfectDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), with sheafification of abelian sheaves and `WEqualsLocallyBijective` for the open-cover topology and for its restriction to every open V. `isPerfect_derivedDual` (the first assertion of Tag 08DQ) proves that if K in D(𝒪_X) is perfect, so is its dual K^∨ = RSheafHom(K, 𝒪_X) (`derivedDual`). Perfectness is `(ringedSite Rc).IsPerfect`, the notion of Tag 08G5 for the site of opens. Everything is in one universe u.

The theorem is the ringed-site result `RingedSite.isPerfect_derivedDual` read on the site of opens. As the docstring explains, over a member V of a covering on which K is modelled by a strictly perfect complex E, the restriction of K^∨ is the class of SheafHom(E, 𝒪_V), which is strictly perfect because the dual of a direct summand of a finite free module is again one.

The module docstring also lists the strict perfectness of SheafHom(E, 𝒪_X[0]), the dual of a direct summand of a finite free module, and a bijectivity on H⁰; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DQ](https://stacks.math.columbia.edu/tag/08DQ) | `isPerfect_derivedDual` | the dual of a perfect object is perfect |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.bijective_derivedTensorDualGlobalSectionsMap`, `Stacks.SheafOfModules.isDirectSummandOfFiniteFree_dual`, `Stacks.SheafOfModules.isStrictlyPerfect_sheafHomComplex_structureSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
