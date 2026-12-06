# Flat finitely presented algebras are pseudo-coherent

Module `StacksFrontier.RingTheory.PseudoCoherentMap.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.PseudoCoherent.of_flat_of_finitePresentation`: a finitely presented `A`-algebra `B` that is flat over `A` is pseudo-coherent; `RingHom.PseudoCoherent.of_flat_of_finitePresentation` is the same for a flat ring map of finite presentation. The proof replaces `B` by the quotient of a polynomial presentation and, by Stacks 0675, checks that `B` in degree zero is pseudo-coherent over each polynomial algebra `P` presenting it. Through a finite-type model obtained by descent, a finitely presented `P`-module that is flat over `A` has a finite free presentation whose kernel is again finitely presented and flat over `A`; iterating gives `m`-pseudo-coherence for every `m`.

`RingHom.isPerfectRingMap_of_flat_of_finitePresentation`, for `A` and `B` in one universe, adds `RingHom.IsPerfectRingMap A B` for every certified derived tensor product: `B` in degree zero is its own flat resolution, so it has Tor amplitude in `[0, 0]`. `HomologicalComplex.flat_single_obj_X` says that the terms of a complex concentrated in one degree on a flat module are flat.

The module docstring refers to `Algebra.Perfect.of_flat_of_finitePresentation`, which this file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/PseudoCoherentMap/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
