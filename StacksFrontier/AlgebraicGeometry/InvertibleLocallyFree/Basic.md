# Rank-one local trivializations and invertibility tools

Module `StacksFrontier.AlgebraicGeometry.InvertibleLocallyFree.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a site (C, J), with structure sheaf `structureSheaf O hO`, and assume weak sheafification and `WEqualsLocallyBijective` for abelian groups on J.

`sheafifyForgetIso` says that sheafifying a sheaf of modules, viewed as a presheaf, gives back the sheaf: the counit of the sheafification adjunction is an isomorphism. Together with the left unitor of presheaves of modules it gives `tensorLeftFunctorUnitIso`: tensoring on the left with the structure sheaf is isomorphic to the identity functor. Hence `isInvertible_of_iso_unit`: a sheaf of modules isomorphic to the structure sheaf is invertible in the sense of `AlgebraicGeometry.SheafOfModules.IsInvertible`, its tensor functor being isomorphic to the identity and so an equivalence.

For the remaining results assume instead the same two conditions on each restricted site `J.over X`. `isFiniteLocallyFreeOfRank_iff_invertible_isFiniteLocallyFreeOfRank` shows that `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L r` and `Stacks.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank L r` are equivalent; they have the same body. A sheaf of modules of fixed finite rank is finite locally free, both for `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree` (`isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank`) and for `Stacks.FiniteLocallyFree.IsFiniteLocallyFree` (`finiteLocallyFree_isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank`). Finally, `exists_coversTop_nonempty_iso_unit_of_isFiniteLocallyFreeOfRank_one` shows that a sheaf of modules L finite locally free of rank one has a family of objects X i covering the terminal object with `L.over (X i)` isomorphic to the restricted structure sheaf: a local basis with one element is a trivialization.

The restriction of the structure sheaf to `Over X`, the invertibility of L on the members of such a covering, and clause 1 of Tag 0B8M under a descent hypothesis, all announced in the module docstring, are not in this file.

Stacks Project, Tag 0B8M, Tag 01CS, Tag 01C6, Tag 0B8K, Tag 05P2 and Tag 05NA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleLocallyFree/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 7 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.InvertibleLocallyFree.InvertibleIsLocal`, `Stacks.InvertibleLocallyFree.exists_coversTop_isInvertible_over_of_isFiniteLocallyFreeOfRank_one`, `Stacks.InvertibleLocallyFree.isInvertible_of_isFiniteLocallyFreeOfRank_one_of_invertibleIsLocal`, `Stacks.InvertibleLocallyFree.isInvertible_of_isTrivial`, `Stacks.InvertibleLocallyFree.isSheaf_over`, `Stacks.InvertibleLocallyFree.overPresheaf`, `Stacks.InvertibleLocallyFree.structureSheaf_over`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
