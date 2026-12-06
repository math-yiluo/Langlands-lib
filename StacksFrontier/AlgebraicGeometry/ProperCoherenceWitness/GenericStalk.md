# Annihilating the generic stalk of a closed pushforward

Module `StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.GenericStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme morphism i : Z → X, `smul_pushforward_eq_zero_of_app_eq_zero`: a section b ∈ Γ(X, V) whose image in Γ(Z, i⁻¹V) is zero acts by zero on the sections of i_*N over V, since the scalar action on the direct image factors through that section map.

For a closed immersion i : Z → X with Z integral and ξ the generic point of Z, `isMaximalIdealAnnihilated_pushforward` combines this with `Tag01YEStalkBridge.isMaximalIdealAnnihilated_of_app_killed` to show that the maximal ideal of the ambient local ring at the image of the generic point kills the stalk of i_*N. The equivalent formulation `stalkKilledByMaximalIdeal_pushforward` applies to any module N on Z; neither coherence nor a length assertion is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/GenericStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
