# Pseudo-coherence of a right-derived pushforward value

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.FromAffineSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes i : X → Y, an object E of D(𝒪_X) and m ∈ ℤ, `Scheme.Modules.IsPseudoCoherentFromAfterPushforward i E m` means that some cochain complex K represents E and that some cocone exhibiting the value at K of the right derived functor of K ↦ Q_Y(i_*K), with respect to the quasi-isomorphisms (`Functor.IsRightDerivedValueAt`, Stacks 05S9), has an m-pseudo-coherent vertex on Y in the sense of Stacks 08CB. Here i_* is applied degreewise before localizing. The existence of this value is part of the predicate; the definition does not require exactness of i_* or assert that all such values exist.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/FromAffineSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
