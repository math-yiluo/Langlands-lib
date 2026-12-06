# Internal-Hom composition through the structure sheaf

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.CompositionStructureSheafMiddle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site, `O[0]` the structure sheaf placed in degree zero, and `E`, `I` complexes of `O`-modules. `structureSheafHomEvaluation_comp_diagonalMap` says that evaluation at the unit section `SheafHom(O[0], I) ⟶ I` followed by the diagonal map of Stacks 0A93 at `O[0]` equals `SheafHom(O[0], −)` applied to `diagonalTensorUnit`; it is proved by cancelling the evaluation isomorphism on `Tot(I ⊗_O O[0])` and using naturality of evaluation. `compositionMap_structureSheafMiddle_comp_homMap` is the commuting square identifying the composition morphism at `O[0]` with the tensor–Hom interchange morphism, after reading `SheafHom(O[0], I)` as `I` and `SheafHom(E, I)` as `SheafHom(E, Tot(I ⊗_O O[0]))`; it follows by rewriting with naturality of the composition morphism in its target.

If `E` has finitely many nonzero terms, each satisfying `IsFiniteFreeSummand`, and the topology admits sheafification of abelian groups with `WEqualsLocallyBijective`, then `compositionMap_structureSheafMiddle_quasiIso_of_isFiniteFreeSummand` shows that the composition morphism

`Tot(SheafHom(O[0], I) ⊗_O SheafHom(E, O[0])) ⟶ SheafHom(E, I)`

is a quasi-isomorphism for any `I`. The interchange morphism is a quasi-isomorphism at this source, and the square flanks it with two isomorphisms.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/CompositionStructureSheafMiddle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
