# Detecting inverse sections by global pairings

Module `StacksFrontier.AlgebraicGeometry.PicardBaseChange.GlobalGenerationPairing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module `L` on a scheme with a generating family of global sections, `exists_mem_nonvanishingLocus_of_generatingSections` shows that the nonvanishing loci of those sections cover the scheme. Indeed, at each point the germs of the generators span the stalk, so one of them does not vanish there.

`exists_globalSectionsMulNegOne_ne_zero` shows that every nonzero global section of the inverse tensor power has nonzero product `globalSectionsMulNegOne L s t` with some global section `s` of `L`. If every product were zero, then on the nonvanishing open of each generator, pairing with that generator is injective, which forces the inverse section to restrict to zero. The sheaf property on the covering would make that section zero globally. This does not claim that some product is a unit.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicardBaseChange/GlobalGenerationPairing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
