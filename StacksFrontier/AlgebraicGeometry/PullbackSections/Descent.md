# Descent of flat base change comparisons

Module `StacksFrontier.AlgebraicGeometry.PullbackSections.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A comparison between source and target sections can be checked on a finite cover after flat extension of scalars. The file formulates the gluing argument for modules indexed by an abstract frame of opens.

## Data and results

`Stacks.FlatSectionsDescent.Comparison` packages A-modules M(U), B-modules N(U) for an A-algebra B, their compatible restriction maps, and A-linear comparisons M(U) → N(U) that commute with restriction. Both families satisfy separation for covers, and M has gluing for two opens. `Comparison.baseChangeMap` extends each comparison to a B-linear map from B ⊗ M(U), over A, to N(U).

- `Comparison.injective_baseChangeMap_of_iSup` assumes B is flat over A and U is the union of finitely many opens. Injectivity of the base-changed map B ⊗ M(V) → N(V) on each open V of the cover implies its injectivity on U.
- `Comparison.bijective_baseChangeMap_of_iSup` assumes the same flatness and finite cover. Bijectivity of the base-changed maps on each open and their injectivity on every pairwise intersection imply bijectivity of the base-changed map on U.
- In the abstract module lemmas, `injective_liftBaseChange_of_pi` uses a finite family of source maps with zero joint kernel and comparisons on the pieces whose base changes are injective. `bijective_liftBaseChange_of_pair` gives the two-open step under the commuting restriction, separation and source gluing hypotheses. The file also provides pure-tensor tests for identifying a base change comparison and its bijectivity (`liftBaseChange_eq_of_tmul`, `bijective_liftBaseChange_of_tmul`).

Tensoring with a flat module preserves the injection into the finite product of sections and the exactness of the source sequence ending in the difference of the two restrictions to the intersection. The two-open argument glues the lifted pair and uses target separation to recover the target section. Induction uses frame distributivity to express the intersection with a partial union as a finite union of pairwise intersections.

The comparison data live over one frame shared by both families. Flatness is a hypothesis of the descent theorems, and the target sheaf axiom used is separation. These results supply the gluing step for the degree-zero flat base change result associated to Stacks Project Tag 02KH, part (2). The file also cites Tag 058S.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackSections/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 28 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FlatSectionsDescent.isBaseChange_of_bijective_liftBaseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
