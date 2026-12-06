# Eventually constant diagrams and inverse systems

Module `StacksFrontier.CategoryTheory.EssentiallyConstant.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A filtered diagram whose maps out of a fixed index are all isomorphisms is essentially constant as an ind-object (`isEssentiallyConstantInd_of_isEventuallyConstantFrom`). Its value is the object at that index, and the identity supplies the splitting of the corresponding coprojection. For a cofiltered diagram the dual eventual constancy condition gives essential constancy of the opposite diagram `M.op` (`isEssentiallyConstantInd_op_of_isEventuallyConstantTo`). For a nonempty directed set `I`, the predicate `IsEssentiallyConstantInverseSystem` on `M : Iᵒᵖ ⥤ C` is defined by applying this ind-object condition to `M.op`, and `isEssentiallyConstantInverseSystem_of_isEventuallyConstantTo` is the corresponding case of the cofiltered statement.

The module docstring also announces a predicate for directed systems and the existence of a colimit, respectively a limit, for essentially constant systems; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05PV](https://stacks.math.columbia.edu/tag/05PV) | `IsEssentiallyConstantInverseSystem` | directed inverse system |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/EssentiallyConstant/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.IsEssentiallyConstantInverseSystem.hasLimit`, `CategoryTheory.IsEssentiallyConstantSystem`, `CategoryTheory.IsEssentiallyConstantSystem.hasColimit`, `CategoryTheory.isEssentiallyConstantSystem_of_isEventuallyConstantFrom`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
