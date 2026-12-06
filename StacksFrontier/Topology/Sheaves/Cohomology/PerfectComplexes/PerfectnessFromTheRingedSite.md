# Perfectness on the site of opens implies perfectness on the ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.PerfectnessFromTheRingedSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u. A complex E of 𝒪_X-modules has two notions of perfectness in the library. `IsPerfectComplex E` (Tag 08CM, ringed spaces) asks for one open covering X = ⋃ Uᵢ and, for each i, a strictly perfect complex P on the open subspace Uᵢ with a quasi-isomorphism P → E|_{Uᵢ}. The site notion `(ringedSite X).IsPerfectComplex E` (Tag 08G5) asks, for every open U, for a covering presieve of U and, over each member V, a strictly perfect complex of modules over the slice of the site of opens over V with a quasi-isomorphism to the restriction of E there.

## Main results

- `isPerfectComplex_of_ringedSite`: the site notion implies `IsPerfectComplex E`.
- `isPerfect_of_ringedSite`: for an object K of D(𝒪_X), with `HasDerivedCategory` in an arbitrary universe d, perfectness for the site of opens implies `IsPerfect K`; both mean that K is the image of a perfect complex.
- `isStrictlyPerfect_of_slice`: a strictly perfect complex of modules over the slice over V is carried to a strictly perfect complex on the open subspace V by the slice-to-subspace equivalence `sheafOfModulesEquivRestrict X V`.
- `exists_subspace_model`: a strictly perfect complex P over the slice with a quasi-isomorphism P → E|_V gives a strictly perfect Q on the open subspace V with a quasi-isomorphism Q → R, for any complex R equal to the image of E|_V under that equivalence.

For the first result, the hypothesis is used only at U = X: the opens that admit an arrow of the chosen presieve cover X, because the sieve they generate covers X, and `exists_subspace_model` supplies the model on each. `isStrictlyPerfect_of_slice` uses that the equivalence sends the structure sheaf to the structure sheaf, hence a direct summand of a finite free module to one, and compares the two direct-summand predicates through their characterisations as retracts of free modules. The equivalence is additive and preserves homology (instances `sheafOfModulesEquivRestrict_functor_additive` and `sheafOfModulesEquivRestrict_functor_preservesHomology`), so quasi-isomorphisms are carried along.

## Watch for

Only this direction is proved; the converse is not in the file. The local instance `hasDerivedCategoryRingedSiteModules` gives the sheaves of modules of the ringed site of X the `HasDerivedCategory` instance of `OXMod X`, so that the two derived categories are the same type. The module docstring also cites Tags 08FL and 08C4.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/PerfectnessFromTheRingedSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
