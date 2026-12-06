# An accessibility criterion for completion classes

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.TerminationOrder`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`completionClass` records the maximal-ideal-adic completion of a local ring up to ring isomorphism. For Noetherian local rings it identifies the same regularity status across equal completion classes. The relation `blowUpSingularRel` records a predecessor as the completion class of a singular stalk of the maximal-ideal blowup of a rational double point situation.

The accessibility result `acc_completionClass_of_descent` starts with an invariant of an element of the maximal ideal, preserved by ring isomorphism and completion. In the descent hypothesis, each new singular point either has accessible completion class already or preserves the invariant along the stalk map, has unchanged residue field, and has its extended maximal ideal cut out by the transformed element. The proof is by contradiction: if the class is not accessible, `exists_blowUp_point_of_descentStage` gives a rule for choosing centres over the completion of the ring, starting at its closed point, along which every local ring is that of a Situation with inaccessible class; `exists_isRegularLocalRing_of_pointBlowupStep` then produces a regular such local ring, which a Situation cannot have. So every situation whose ring has an element with the invariant has accessible completion class.

A levelled version, `acc_completionClass_of_levels`, makes the accessible cases those whose own blowup is regular or which have an invariant of strictly lower level; if moreover every situation has a regular blowup or an element with an invariant at some level, the completion class of every situation is accessible, by strong induction on the level. The invariant, its preservation, and the geometric step are hypotheses, not constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/TerminationOrder.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
