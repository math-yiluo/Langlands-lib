# Finite local freeness and degree of invertible sheaves

Module `StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry` shows that the two predicates of finite local freeness on a site, `IsFiniteLocallyFree` and `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`, agree, given weak sheafification and `WEqualsLocallyBijective` for abelian groups on slice sites: they have the same single field. The instance `isFiniteLocallyFreeOfRank_one_of_isInvertible` says that on a scheme an invertible module, in the sense of `AlgebraicGeometry.SheafOfModules.IsInvertible`, is finite locally free of rank one (Tag 0B8M, clause 2).

For f : X ⟶ Spec k proper over a field k with `topologicalKrullDim X ≤ 1` and an invertible L, `invertibleCurveDegree_eq_curveDegree_one` gives `invertibleCurveDegree k f hdim L = curveDegree k f hdim L 1` with no local-freeness hypothesis. `invertibleCurveDegree_eq_zero_of_iso_unit` shows that the degree is 0 when L ≅ 𝒪_X, by isomorphism invariance of the degree and its vanishing on the structure sheaf.

The finite presentation of an invertible module, announced in the module docstring, is not in this file. The docstring calls the two invertibility classes distinct constants; in the imported library `AlgebraicGeometry.SheafOfModules.IsInvertible` is an abbreviation of `Stacks.SheafOfModules.IsInvertible`.

Stacks Project, Tag 01CS, Tag 01C6, Tag 0B8M, Tag 0AYR, Tag 0AYX and Tag 0B40.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleClasses/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.isFinitePresentation_of_isInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
