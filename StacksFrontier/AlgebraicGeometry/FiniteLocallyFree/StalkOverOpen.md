# Finite free stalks from a finite generating trivialization

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.StalkOverOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M be a sheaf of modules on a scheme X, W an open of X, and σ generating sections of `M.over W` indexed by a finite type, with invertible structure map σ.π, so that M is free on σ.I over W. The theorem `free_stalk_finitePresentation_of_generatingSections` shows that at every z ∈ W the stalk of M is a finite free module over the local ring of X at z, and that there is an open V₂ containing z on which the pullback of M is of finite presentation; the proof takes V₂ = W.

The stalk statement comes from the linear equivalence of the stalk with finitely supported functions on σ.I (`Stacks.StalkFreeBridge.nonempty_stalkLinearEquiv`), read as a basis. For finite presentation, `Stacks.Modules.restrictIsoFree` and `restrictFunctorIsoPullback` identify the pullback of M to W with the free sheaf on σ.I, which is of finite presentation because σ.I is finite.

The results announced in the module docstring for a module finite locally free over an open in the slice-site sense are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/StalkOverOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_freeIso_over_of_isFiniteLocallyFree_over`, `AlgebraicGeometry.exists_generatingSections_of_isFiniteLocallyFree_over`, `AlgebraicGeometry.free_stalk_finitePresentation_of_isFiniteLocallyFree_over`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
