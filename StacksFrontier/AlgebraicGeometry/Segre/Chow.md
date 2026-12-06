# Dense Chow modification from integral Segre monomorphisms

Module `StacksFrontier.AlgebraicGeometry.Segre.Chow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assuming `HasSegreMonoZ`, that each pair of integral projective spaces admits a monomorphism of its product into an integral projective space, a separated, quasi-compact, locally finite type morphism over a Noetherian base has a dense Chow modification (`hasDenseChowModification_of_hasSegreMonoZ`). The proof converts the assumed monomorphisms to integral closed immersions, pulls these back to the base, and applies the dense Chow modification result conditional on relative Segre embeddings. The module docstring also announces the corresponding statement without the dense-open clause; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/Chow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hasChowModification_of_hasSegreMonoZ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
