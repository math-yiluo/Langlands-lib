# An exact pairing from one triangle identity

Module `StacksFrontier.CategoryTheory.Monoidal.RigidJointlyFaithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a monoidal category `C`, let `coev : 𝟙_ C ⟶ X ⊗ Y` and `ev : Y ⊗ X ⟶ 𝟙_ C` satisfy the single triangle identity `coev ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ev = (λ_ X).hom ≫ (ρ_ X).inv`. Then `whiskerRight_transpose_comp_evaluation` recovers any `f : W ⊗ X ⟶ T` from its transpose `W ⟶ T ⊗ Y` along `coev` by evaluating along `ev`. `whiskerRight_snake_comp_evaluation` applies this to the snake endomorphism of `Y`: whiskered with `X` and followed by `ev`, it gives `ev`.

`ExactPairing.ofEvaluationCoevaluation` makes `(coev, ev)` an exact pairing `ExactPairing X Y` under the further hypothesis that `c ▷ X ≫ ev = ev` holds for an endomorphism `c` of `Y` only if `c = 𝟙 Y`: this hypothesis turns the previous lemma into the second triangle identity.

The module docstring describes only a criterion for an exact pairing through a jointly faithful family of monoidal functors, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/RigidJointlyFaithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.ExactPairing.ofJointlyFaithful`, `CategoryTheory.ExactPairing.ofJointlyFaithful_coevaluation`, `CategoryTheory.ExactPairing.ofJointlyFaithful_evaluation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
