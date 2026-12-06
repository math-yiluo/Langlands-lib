# Local kernel presentations and coherence of sheaf-hom

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomSlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F and G be sheaves of modules on a ringed space. If F is finitely presented, then near any point the sheaf of homomorphisms from F to G is the kernel of a map between finite direct sums of the restricted G.

## Main definitions and results

For V ⟶ U in the slice of opens over U, `Stacks.SheafOfModules.sheafHomOverEquiv` identifies sections over V of the sheaf-hom restricted to U with morphisms F|_V ⟶ G|_V of sheaves on the slice site at V. The equivalence packages the underlying presheaf morphism as a sheaf morphism. `evalAt` evaluates local morphisms at a fixed section of F over U, restricted as needed. For a finite family of sections, `sheafHomToSigma` collects these evaluations in a direct sum of copies of G|_U. The relation matrix gives the map `sigmaMatrix` from generator coordinates to relation coordinates by multiplication by restricted coefficients and summation.

`nonempty_sheafHomOver_iso_kernel` takes a `LocalPresentation` P of F at a point and identifies the sheaf-hom restricted to its neighbourhood with the kernel of `sigmaMatrix` for its relation matrix. The evaluations annihilate the relations, so the comparison factors through the kernel. On each group of sections it is injective because a morphism is determined by its values on generators (`homCoords_injective`). It is surjective because a tuple satisfying the matrix relations kills all relations locally, hence kills the kernel of the free presentation and descends to F (`kernelι_comp_freeToOver_eq_zero`, `exists_homCoords_eq`). Being bijective on sections makes the comparison an isomorphism (`isIso_of_bijective_app`).

`sheafHom_locallyKernelFiniteCoproduct` obtains a local presentation from finite presentation of F at each point. `sheafHom_isCoherent` concludes that the sheaf-hom is coherent when G is coherent, by the local kernel criterion of Tag 01BY.

## Watch for

The comparison in this file is stated on sections, not as a sheaf-level isomorphism with a new internal hom on the iterated slice. The main results use the site of opens of a space, everything in one universe, and the library’s predicate `Stacks.SheafOfModules.IsCoherent`; F is assumed `IsFinitePresentation`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CQ](https://stacks.math.columbia.edu/tag/01CQ) | `sheafHom_locallyKernelFiniteCoproduct` | local kernel presentation |
| [01CQ](https://stacks.math.columbia.edu/tag/01CQ) | `sheafHom_isCoherent` | coherence of internal Hom |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomSlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 46 declarations of the source file 44 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.resROver_eq_resR`, `Stacks.SheafOfModules.sheafHomOverEquiv_eval`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
