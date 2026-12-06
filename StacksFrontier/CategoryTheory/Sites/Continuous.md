# Completing spans and coequalizing pairs across equivalences

Module `StacksFrontier.CategoryTheory.Sites.Continuous`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An equivalence of categories transports the existence of a cocone on every span and the existence of a coequalizing arrow for each parallel pair. The proofs of `hasSpanCocone_of_equivalence` and `hasCoequalizingHom_of_equivalence` first apply the inverse functor to the given diagram, choose the completing arrows there, then transfer them back using the equivalence counit. The required commutativity is the compatibility of composition with this transport, `comp_counitInv_app_map_assoc`.

The module docstring announces results on the adjoints of restriction along a continuous functor of sites (exactness on finite connected shapes, and invertibility of a unit and a counit for fully faithful functors); none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Continuous.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.isIso_sheafAdjunctionCocontinuous_counit`, `CategoryTheory.Functor.isIso_sheafAdjunctionContinuous_unit`, `CategoryTheory.Functor.isIso_unit_of_sheafPushforwardContinuous`, `CategoryTheory.Functor.preservesLimitsOfShape_sheafPullback`, `isAlmostDirected_costructuredArrow`, `isIso_iff_isIso_hom_app`, `lanCompEvaluationIsoColim`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 9 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
