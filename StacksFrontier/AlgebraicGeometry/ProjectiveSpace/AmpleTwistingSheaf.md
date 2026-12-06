# Ampleness of the hyperplane sheaf

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isAmple_twistingSheaf_of_commonDegreeCover` proves ampleness of the corresponding twist on a quasi-compact Proj when the whole space has a finite standard-open cover in one positive degree and that twist is invertible. For the polynomial model of projective space, the degree-one variable opens give the required cover. The file establishes quasi-compactness and invertibility of every integer twist there and deduces ampleness of 𝒪(1).

The hyperplane sheaf on projective space over an arbitrary scheme S is invertible. If S is affine, `isAmple_projectiveSpaceTwistingSheaf` proves its ampleness by pulling back from integral projective space along the affine projection. This supplies `twistAmpleOverAffine`.

For a quasi-compact f : X → S with S affine, `isRelativelyAmple_of_exists_hasImmersionTwistOver` shows relative ampleness of an invertible L when some positive tensor power of L is the pullback of the hyperplane sheaf by an immersion over S. This is implication (5) ⇒ (2) of Tag 01VT; no equivalence of the conditions is asserted here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.2.5 | `isInvertibleModule_twistingSheaf_homogeneousSubmodule` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/AmpleTwistingSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.tfae_of_immersionTwistGapUniform`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
