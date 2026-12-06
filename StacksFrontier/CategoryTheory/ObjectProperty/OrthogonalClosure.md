# Closure and order properties of orthogonals

Module `StacksFrontier.CategoryTheory.ObjectProperty.OrthogonalClosure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `P` be a property of objects of a category with zero morphisms; `P.leftOrthogonal` holds for the objects `X` such that every morphism `X ⟶ Y` with `P Y` is zero. `leftOrthogonal.instIsStableUnderRetracts` shows that `P.leftOrthogonal` is stable under retracts: a morphism out of a retract factors through the object it is a retract of. `leftOrthogonal.instIsClosedUnderColimitsOfShape` shows that it is closed under colimits of any shape `J`: a morphism out of the colimit into an object of `P` vanishes on every leg of the colimit cocone, hence vanishes. `rightOrthogonal_antitone`: if `P ≤ Q`, then `Q.rightOrthogonal ≤ P.rightOrthogonal`.

The module docstring also announces the dual statements (retracts and limits for the right orthogonal, antitonicity of the left orthogonal); they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/ObjectProperty/OrthogonalClosure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.leftOrthogonal_antitone`, `CategoryTheory.ObjectProperty.rightOrthogonal.instIsClosedUnderLimitsOfShape`, `CategoryTheory.ObjectProperty.rightOrthogonal.instIsStableUnderRetracts`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
