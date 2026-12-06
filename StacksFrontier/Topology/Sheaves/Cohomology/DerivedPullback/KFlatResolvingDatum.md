# K-flat resolutions of complexes of modules on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.KFlatResolvingDatum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Y be a ringed space (`RingedSpace.{u, u}`). The file defines the class of K-flat complexes of 𝒪_Y-modules and shows that it resolves every complex, which is the first half of the resolving datum used to construct the derived pullback Lf^* along a morphism f : X ⟶ Y.

- `KFlatComplex Y K`: the complex K of 𝒪_Y-modules is K-flat for the sheaf tensor product `sheafTensor`, in the sense of `CochainComplex.KFlatBifunctor.KFlat` (Tot(G ⊗_{𝒪_Y} K) is acyclic for every acyclic complex G). The local instance `hasMapBifunctorSheafTensor` provides the total complexes Tot(K₁ ⊗_{𝒪_Y} K₂) that this needs.
- `exists_kFlatResolution` (Tag 06YF): every complex G of 𝒪_Y-modules receives a quasi-isomorphism K ⟶ G from a K-flat complex K whose terms are flat 𝒪_Y-modules and which is surjective in every degree. It restates the result for ringed sites at the site of opens of Y.
- `IsKFlat Y`: the same class as a property of objects of the homotopy category K(𝒪_Y).
- `hasResolutions_isKFlat`: `HasResolutions (IsKFlat Y)`, that is, every object of K(𝒪_Y) receives a quasi-isomorphism from a K-flat one.

`HasDerivedCategory.standard` is a local instance, but no statement of the file mentions a derived category.

The module docstring also announces the existence of Lf^* from the second half of the datum, its absoluteness and the adjunction Lf^* ⊣ Rf_*; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/KFlatResolvingDatum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.KFlatDerivedPullback.comp_isLeftDerivedFunctor_of_kFlat`, `Stacks.Cohomology.KFlatDerivedPullback.derivedPullbackPushforwardAdjunction_of_kFlat`, `Stacks.Cohomology.KFlatDerivedPullback.pullbackOnHomotopy_hasLeftDerivedFunctor_of_kFlat`, `Stacks.Cohomology.KFlatDerivedPullback.pullbackOnHomotopy_hasPointwiseLeftDerivedFunctor_of_kFlat`.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
