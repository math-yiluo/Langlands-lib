# Chow modifications and their transport

Module `StacksFrontier.AlgebraicGeometry.Limits.ChowLemma`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The proposition `HasChowModification` asks for a proper surjective morphism π : X′ → X and an immersion of X′ into the projective space `StacksProjectiveSpace n S` over S compatible with X → S. It does not require π to be an isomorphism over a dense open.

The lemma `HasChowModification.of_isClosedImmersion` transfers such a modification from g : Y → S to f : X → S when f factors through g by a closed immersion X → Y, by pullback along that immersion. The lemma `HasChowModification.of_isPullback` also transfers it under a base change of S, using the base-change comparison for projective space and stability of properness, surjectivity and immersions. The file also records Noetherianity for quasi-compact schemes locally of finite type over the terminal scheme and basic finite-type and quasi-compact facts for empty schemes. It does not prove the general existence theorem. The trivial case of a morphism that already factors through an immersion into projective space, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ChowLemma.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.HasChowModification.of_isImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
