# Finite type and coherence under finite pushforward

Module `StacksFrontier.AlgebraicGeometry.PushforwardCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite morphism `f : X ⟶ Y` and a quasi-coherent module `F` of finite type, `isFiniteType_pushforward_of_isFinite` proves `f_* F` of finite type, with no Noetherian hypothesis. Each affine open `V ⊆ Y` has affine preimage, and the restricted morphism is finite. The affine result computes finite type there, and the restriction–pushforward comparison identifies the resulting module with `(f_* F)|_V`. `isFiniteTildeOn_of_isFiniteType_restrict` converts those restrictions into finite modules in the affine presentations and yields the local finite-type criterion.

When `Y` is locally Noetherian and `F` is quasi-coherent and coherent, the instance `pushforward_isCoherent_of_isFinite` combines the finite-type conclusion with quasi-coherence of the pushforward to obtain coherence, for the predicate `_root_.SheafOfModules.IsCoherent`. The Noetherian assumption enters only the coherence conclusion here. The module docstring also announces a variant for the library's other coherence predicate and coherence of the higher direct images; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.PushforwardCoherent.isCoherent_higherDirectImage_of_isFinite`, `Stacks.AlgebraicGeometry.PushforwardCoherent.stacksPushforward_isCoherent_of_isFinite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
