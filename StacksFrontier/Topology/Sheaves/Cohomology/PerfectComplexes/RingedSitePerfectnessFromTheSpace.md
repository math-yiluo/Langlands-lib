# Perfectness on a ringed space implies perfectness on the site of opens

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.RingedSitePerfectnessFromTheSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u. For an open V, `sheafOfModulesEquivRestrict X V` is the equivalence between modules over the slice of the site of opens over V and modules on the open subspace V; this file goes from the subspace to the slice, the opposite direction to that of an imported file.

## Main results

- `isPerfect_ringedSite_of_isPerfect`: an object K of D(𝒪_X) that is perfect for the ringed space (`IsPerfect K`, Tag 08CM) is perfect for the ringed site of opens of X (Tag 08G5). Together with `isPerfect_of_ringedSite` of the imported file, the two notions agree.
- `isStrictlyPerfect_of_subspace`: the inverse of the equivalence carries a strictly perfect complex on the open subspace V to a strictly perfect complex over the slice over V.
- `sliceEquivInverseUnitIso`: the inverse of the equivalence sends the structure sheaf of the subspace to that of the slice. `sliceEquivInverseFunctorComplexIso`: going from the slice to the subspace and back is isomorphic to the identity on complexes, degreewise by the unit of the equivalence.
- `isTerminalTop`: the open ⊤ is a terminal object of the category of opens.

The site-level statement asks for a covering of every open; the proof needs only one, because an imported lemma (Tag 08G6, part (1)) gives perfectness from a covering of a terminal object with strictly perfect models in the derived categories of the slices. K is the image of a perfect complex E, and the covering X = ⋃ Uᵢ that 08CM gives for E is read as a presieve on ⊤. On Uᵢ the strictly perfect model P with a quasi-isomorphism P → E|_{Uᵢ} is moved to the slice by `isStrictlyPerfect_of_subspace`; the inverse equivalence preserves homology, so the image of the quasi-isomorphism becomes an isomorphism in the derived category of the slice, and cancelling the unit identifies its target with the derived restriction of K.

## Watch for

The site part assumes sheafification of abelian presheaves on the site of opens and on its slices, with the locally bijective morphisms as the sheafification equivalences, and `HasDerivedCategory` instances in a common universe d for 𝒪_X and for the modules over every slice. The local instances `hasDerivedCategoryRingedSiteModules'` and `hasDerivedCategoryRingedSiteSliceModules` restate these instances for the sheaves of modules of the ringed site of X, as the site-level statements write them. The module docstring also cites Tag 08DQ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RingedSitePerfectnessFromTheSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
