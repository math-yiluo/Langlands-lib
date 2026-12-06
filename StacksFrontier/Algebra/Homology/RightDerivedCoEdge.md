# The second cohomology comparison and the first edge in degree one

Module `StacksFrontier.Algebra.Homology.RightDerivedCoEdge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive left exact functor Q of abelian categories, `mapCyclesIso` identifies Q applied to cycles with the cycles after Q, since cycles are kernels. The compatibility with the map into cycles lets `homologyToMapHomology` descend to Hⁿ(QC) → Q(Hⁿ(C)). For additive P preserving injectives and with injective resolutions in the source and intermediate category, `secondEdgeApp` applies this degreewise comparison to P of a chosen resolution, giving Rⁿ(Q∘P)(X) → Q(RⁿP(X)).

If P is also left exact, `mono_edge_app_one` makes the first edge R¹Q(PX) → R¹(Q∘P)(X) monic for additive Q. Exactness at the augmented degree zero permits a partial retraction of the comparison in degrees zero and one. Injectivity of the resolution terms lets the difference from the identity be expressed by a homotopy through degree one; after Q this gives injectivity on degree-one cohomology (`mono_homologyMap_map_one`, for any comparison from an injective resolution of `P X` to `P` applied to a resolution of `X` that respects the augmentations). The partial retraction is not a retraction of full complexes.

The module docstring also announces the natural transformation `Rⁿ(Q∘P) ⟶ Q∘RⁿP` assembled from these components, its computation on an arbitrary injective resolution, and the vanishing of its composite with the first edge morphism in positive degrees; none of these is in the file, which keeps only the component `secondEdgeApp`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/RightDerivedCoEdge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 64 declarations of the source file 42 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
