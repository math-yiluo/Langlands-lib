# Relative ampleness from an immersion and a positive twist

Module `StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`HasRelativeTwistImmersion f L`, for f : X ⟶ S and an invertible L, means there are a scheme P with a morphism p : P ⟶ S, an invertible 𝒪_P-module M ample relative to p, and an immersion i : X ⟶ P with i ≫ p = f and L ≅ i^* M. `AmplePullbackGap` is a separate hypothesis (Tag 0B3E): for every immersion j : A ⟶ B with A quasi-compact and every ample invertible 𝒪_B-module N, the pullback j^* N is ample.

Given this hypothesis and f quasi-compact, `isRelativelyAmple_of_hasRelativeTwistImmersion` proves relative ampleness of L. For each affine open V of S, the preimage f⁻¹(V) = i⁻¹(p⁻¹(V)) is quasi-compact. The restricted pullback identifies with pullback along the induced immersion into p⁻¹(V), using the comparisons of iterated pullbacks `modulePullbackPairIso`, `modulePullbackEqIso` and `pullbackSquareIso` (`restrictPullbackIso`), so the hypothesis transfers ampleness (`isAmple_restrict_of_immersion`). `isRelativelyAmple_of_exists_hasRelativeTwistImmersion_tensorPowModule` applies this to a power L^⊗d with d ≥ 1 and descends relative ampleness to L. The pullback-of-ampleness statement is assumed, not proved; the ambient scheme need not be a projective bundle.

The module docstring also announces the implication from all sufficiently high powers, the trivial implication between the two power conditions, and a derivation of `AmplePullbackGap` from three premises; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeVeryAmple/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 9 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.RelativeVeryAmple.amplePullbackGap_of_premises`, `Stacks.RelativeVeryAmple.exists_one_le_and_of_eventually`, `Stacks.RelativeVeryAmple.hasRelativeTwistImmersion_self`, `Stacks.RelativeVeryAmple.isRelativelyAmple_of_eventually_hasRelativeTwistImmersion_tensorPowModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
