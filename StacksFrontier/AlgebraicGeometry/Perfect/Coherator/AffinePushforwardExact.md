# Acyclicity of quasi-coherent modules for affine pushforward

Module `StacksFrontier.AlgebraicGeometry.Perfect.Coherator.AffinePushforwardExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism of schemes `f : X ⟶ Y` and a quasi-coherent `𝒪_X`-module `M`, `AlgebraicGeometry.rightAcyclic_pushforward_of_isQuasicoherent` proves that `M` is right acyclic for the pushforward `f_*` (`Functor.stacksRightAcyclic`, with the standard derived categories): the comparison from `f_*` applied to `M[0]` to the derived pushforward of `M[0]` on bounded-below complexes is an isomorphism.

Pushforward preserves finite limits, so by the criterion `Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus` it suffices that `Rⁱ f_* M = 0` for `i > 0`; this vanishing for affine `f` is taken from `Stacks.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom` (Stacks Tag 01XC).

The module docstring also announces that pushforward of quasi-coherent modules along an affine morphism preserves finite limits and finite colimits; those two results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/Coherator/AffinePushforwardExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.affinePushforwardPreservesFiniteColimits`, `AlgebraicGeometry.affinePushforwardPreservesFiniteLimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
