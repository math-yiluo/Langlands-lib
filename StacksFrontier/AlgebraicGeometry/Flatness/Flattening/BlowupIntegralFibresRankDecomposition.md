# Reducing the flattening problem by the number of generic ranks

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.BlowupIntegralFibresRankDecomposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flattening situation D (a `FlatteningSituation`, bundling the hypotheses of Tag 0811 on f : X → S, the module F and the quasi-compact distinguished open U), the file reduces solvability to the case of one generic rank.

`AlgebraicGeometry.freeAtPointOfRank_of_fibre`, for any morphism f, says that if F is free of rank a near some point of a fibre, it is free of rank a near any point of that fibre whose closure contains the fibre: the open neighbourhood meets the closure of that point, hence contains it. `rankLocus a` is the open of X where F is free of rank a near the point, and `rankBase a` is its image in S, open because f is flat and locally of finite presentation. By `mem_rankBase_iff`, a point f(x), with x generic in its fibre, lies in `rankBase a` exactly when F is free of rank a near x. `HasRankIn A` says that every rank of F at a generic point of a fibre over U lies in the finite set A.

`isSolvable_of_card_le_one`: if A has at most one element, D is solvable by the constant-rank case. `isSolvable_of_hasRankIn` proves solvability whenever `HasRankIn A` holds, by induction on a bound for the number of elements of A. It splits U into the disjoint quasi-compact opens where the generic rank is a and where it is another element of A, takes a U-admissible blowup separating the two pieces by Tag 080P, and, the problem being local on the base, solves the piece of rank a by the constant-rank case and the other piece by induction. `exists_point_of_restrict_transform` provides the comparison used there: a point generic in its fibre over the distinguished open of the transformed and restricted situation lies over such a point of the original one, and freeness of any rank at the original point carries over.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresRankDecomposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
