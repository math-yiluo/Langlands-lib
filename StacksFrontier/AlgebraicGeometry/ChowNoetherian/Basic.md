# Chow modifications over a Noetherian base from projective charts

Module `StacksFrontier.AlgebraicGeometry.ChowNoetherian.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`HasAffineProjectiveChart S` asks for every affine scheme locally of finite type over `S` to admit an immersion into some projective space over `S`. `HasDenseChowModification f` requires a proper surjective map to the source of `f`, with domain immersed in projective space over `S` compatibly with the maps to `S`, and which is an isomorphism over a dense open of that source. `HasDenseChowModification.hasChowModification` forgets the dense-open condition.

For a separated finite-type morphism over a Noetherian base, `hasDenseChowModification_of_hasAffineProjectiveChart` proves the dense version assuming `HasAffineProjectiveChart S` and `HasSegreEmbedding S`. Take a finite affine cover of the source whose members contain one common dense open. Embed the cover members in projective spaces and use the Segre input to place the restricted charts of the common open in one projective envelope. The scheme-theoretic image of that open gives an ambient space for proper charts over the original cover. The gluing theorem produces a proper morphism, an isomorphism over the common open, and an immersion into the ambient projective space. The proper morphism is surjective because its image contains the dense open. The empty source is treated separately.

This is the conclusion of Chow's lemma (Tag 0200) under the two projective inputs, not a proof of those inputs here. The module docstring also lists the corresponding statement for `HasChowModification`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChowNoetherian/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hasChowModification_of_hasAffineProjectiveChart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
