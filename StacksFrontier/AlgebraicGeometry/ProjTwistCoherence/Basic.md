# Coherence of twisting sheaves on Noetherian Proj

Module `StacksFrontier.AlgebraicGeometry.ProjTwistCoherence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a nonnegatively graded commutative ring is Noetherian and generated in degree one over its degree-zero part, `isCoherent_twistingSheaf` proves that every integer twist on its Proj is coherent. Degree-one generation makes the twist invertible, and Proj of a Noetherian graded ring is locally Noetherian (Tag 0B5Q). An invertible module on a locally Noetherian scheme is coherent (Tag 01XZ); the proof applies that criterion after passing between the library's two notions of invertible module.

`isCoherent_twistingSheaf_polyGrading` specializes to the standard polynomial grading in finitely many variables over a Noetherian coefficient ring, using Noetherianity and degree-one generation of the polynomial ring. The module docstring also announces the same statement on the library's other model of projective space and a finite-dimensionality result for cohomology over a field; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 2.3.4 | `isCoherent_twistingSheaf` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistCoherence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isCoherent_pullback_projectiveSpaceAtUniverseTwistingSheaf`, `Stacks.ProjectiveCohomology.forall_finiteDimensional_cohomologyOverField_projModel_twistingSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
