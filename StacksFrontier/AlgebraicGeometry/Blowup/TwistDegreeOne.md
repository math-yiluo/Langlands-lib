# Invertible Proj twists for a degree-one-generated algebra

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwistDegreeOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒮 be an ℕ-graded commutative ring generated as an algebra over 𝒮 0 by its degree-one part. `iSup_basicOpen_degreeOne_eq_top` (and `coversTop_basicOpen_degreeOne`, as a covering in the site of opens) shows that the standard opens D₊(f), f of degree one, cover Proj 𝒮; each is affine (`isAffineOpen_basicOpen_degreeOne`, for any f of degree one). `twistingSheafOverBasicOpenDegreeOneIsoUnit` trivializes 𝒪(n) on such a standard open, using the general trivialization of 𝒪(nd) at d = 1. These local trivializations give `isInvertible_twistingSheaf`: 𝒪(n) is invertible for every integer n. `Stacks.Algebra.adjoin_eq_top_of_isScalarTower` passes generation of an algebra up a scalar tower.

The module docstring also announces that each 𝒪(n) is finite locally free of rank one and the corresponding statements for the affine blowup; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.2.5 | `twistingSheafOverBasicOpenDegreeOneIsoUnit` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwistDegreeOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjDegreeOne.isFiniteLocallyFreeOfRank_one_twistingSheaf`, `Stacks.AlgebraicGeometry.ProjDegreeOne.isLocallyTrivial_twistingSheaf`, `Stacks.Blowup.iSup_basicOpen_reesGrading_one_eq_top`, `Stacks.Blowup.isFiniteLocallyFreeOfRank_one_blowUpTwist`, `Stacks.Blowup.isInvertible_blowUpTwist`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
