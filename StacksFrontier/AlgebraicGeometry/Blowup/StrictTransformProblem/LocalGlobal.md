# Local-to-global solvability for strict-transform problems

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformProblem.LocalGlobal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a strict-transform problem D, `restrict` is the problem over a quasi-compact open W of the base (the base changes of the morphism and the module to W, with the distinguished open replaced by its inverse image), and `transform` is the problem after blowing up a centre C whose closed immersion is of finite presentation (the strict transforms of the morphism and the module, over the blowup). `restrict_P` and `transform_P` record that both keep the property P of D. `p_strictTransform_iff` shows that P holds for the strict transform built over `Stacks.Blowup.blowUp` exactly when it holds for the one built over `AlgebraicGeometry.blowUp`.

`isSolvable_of_local` (Tag 080Y, its third paragraph) assumes that P is local on the base: for every strict-transform problem with the same P, if the base is covered by finitely many quasi-compact opens, indexed by a finite type in `Type`, over each of which the restricted pair has P, then the pair has P. If moreover every point of the base has a quasi-compact open neighbourhood on which the restricted problem is solvable, then D is solvable. The locality of P is a hypothesis, not a consequence of the fields of the problem.

The proof chooses a finite subcover with a local solution over each piece, extends each local centre to a finitely presented centre on the base avoiding the distinguished open (`Stacks.Blowup.exists_idealSheafData_comap_eq`), and blows up their product K. Over each piece, K is the local centre times the product of the other extensions, so the blowup in K is a blowup in the local centre followed by a second one; the stability field of D gives P after the second step, and `exists_strictTransformBlowUp_iso_restrict` identifies the result with the strict transform in K over the inverse image of the piece. These inverse images cover the blowup in K, and locality gives P there.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080Y](https://stacks.math.columbia.edu/tag/080Y) | `isSolvable_of_local` | the local-global reduction, the remark's third paragraph; the locality of P on the base is the hypothesis the remark states it under |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformProblem/LocalGlobal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
