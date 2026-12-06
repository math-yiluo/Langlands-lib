# Comparing affine-space presentations by closed immersions

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.ClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map from an affine scheme into affine space over an affine base defined by a coordinate family, `stacks_isClosedImmersion_homOfVector` proves it is a closed immersion if its polynomial evaluation map on global sections is surjective.

Two closed immersions of the same affine scheme into affine spaces over the base, both factoring the same structure map, admit comparison closed immersions into the affine space on the sum of the two index sets (`exists_isClosedImmersion_sum`). Each retains the original coordinates and uses lifts of the other coordinates, available by surjectivity of sections for the original closed immersion. The composites agree on every coordinate and over the base. Reindexing yields the finite n+m version.

If the derived pushforward of E is m-pseudo-coherent for every closed affine-space presentation of a locally finite type map of affine schemes, `exists_isPseudoCoherentFromAfterPushforward_of_forall` yields one such presentation by existence of an immersion. This is the universal-to-existential implication of Tag 09VC; comparing the affine spaces alone does not establish the converse on pseudo-coherence.

The module docstring lists the closed-immersion criterion under its name in the source library, and also announces a closed immersion whose coordinates contain a prescribed family of global sections; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/ClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.AffineSpace.exists_isClosedImmersion_containing`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.AffineSpace.isClosedImmersion_homOfVector` is `AlgebraicGeometry.AffineSpace.stacks_isClosedImmersion_homOfVector` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
