# The colimit of distinguished subalgebras

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.StageColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : K ⥤ CommRingCat be a diagram on a preorder K and τ k : F k → B a cocone. Let P select ℤ-subalgebras of the stages, and consider the preorder of pairs (k, A) with P k A. `Stacks.StageSubalgebra.ringCocone` takes each pair (k, A) to the map A → F k → B, the inclusion followed by τ k (`Stacks.StageSubalgebra.ringCocone_ι_app`). `Stacks.StageSubalgebra.nonempty_isColimit_ringCocone` shows it is colimiting under these hypotheses: K is nonempty and directed; the selected subalgebras are finitely generated and every finitely generated subalgebra of a stage lies in a selected one; every element of B comes from some stage; and two elements of one stage with the same image in B agree at some later stage.

For the elementwise colimit criterion on the pairs, a lifted element of B lies in a singly generated subalgebra and hence in a selected one. A later-stage equality is realized in a selected subalgebra containing the image of the finitely generated source subalgebra. The colimit of underlying sets then reflects to the ring colimit. Separately, `Stacks.preorderToOpDual` is the canonical functor from K to (Kᵒᵈ)ᵒᵖ, with `Stacks.preorderToOpDual_obj` its value on objects; the colimit theorem takes elementwise hypotheses, so no finality of this functor is needed. The stages, the rings and the pairs share one universe.

The variant of the colimit theorem taking a colimit witness for the stage rings, described in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/StageColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.StageSubalgebra.nonempty_isColimit_ringCocone_of_isColimit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
