# H-projective and H-quasi-projective morphisms

Module `StacksFrontier.AlgebraicGeometry.HProjective.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S`, `Stacks.HProjective.IsHProjective f` means a closed immersion into `ℙⁿ_S` over `S` for some `n`, while `Stacks.HProjective.IsHQuasiProjective f` asks for a quasi-compact immersion into such a space. The projection is H-projective by the identity immersion (`isHProjective_over`). These predicates use relative projective space, not the projectivization of a general finite type module.

`isSeparated_projectiveSpaceAtUniverse` gives separatedness of the integral model by separatedness of the Proj of a graded polynomial ring. `over_projectiveSpaceOver` identifies the structure morphism with the projection of the defining pullback, and `isSeparated_over` uses base change to prove its separatedness.

`HasHProjectiveImmersion f` asks for a factorization by an immersion into an H-projective scheme over `S`. If `f` is quasi-compact, `isHQuasiProjective_of_hasHProjectiveImmersion` composes that immersion with the closed immersion into projective space. The resulting immersion is quasi-compact by cancelling the structure morphism of projective space, which is quasi-separated because it is separated. Quasi-compactness is assumed for `f`, not for the intermediate immersion. The two reduction equivalences, the implication from H-projective to H-quasi-projective and the separatedness of both kinds of morphism, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HProjective/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 8 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.HProjective.HasHProjectiveClosedImmersion`, `Stacks.HProjective.IsHProjective.comp_isClosedImmersion`, `Stacks.HProjective.IsHProjective.isHQuasiProjective`, `Stacks.HProjective.IsHProjective.isSeparated`, `Stacks.HProjective.IsHQuasiProjective.isSeparated`, `Stacks.HProjective.isHProjective_iff_hasHProjectiveClosedImmersion`, `Stacks.HProjective.isHQuasiProjective_comp_of_isHProjective`, `Stacks.HProjective.isHQuasiProjective_iff_hasHProjectiveImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
