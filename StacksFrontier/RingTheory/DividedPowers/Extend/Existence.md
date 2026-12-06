# Existence of divided power extension along a ring map

Module `StacksFrontier.RingTheory.DividedPowers.Extend.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let γ be divided powers on an ideal I of A and f : A → B a ring homomorphism. `DividedPowers.Extends γ f` says that `I.map f` carries divided powers δ for which f is a divided power morphism.

- `DividedPowers.DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat`: for a bundled `DividedPowerRing` A and a commutative ring B, γ extends along f when `I.map f = ⊥`, when I is principal, or when f is flat (`RingHom.Flat`).
- `DividedPowers.DividedPowerRing.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat` chooses such δ under the same alternatives, and `DividedPowers.DividedPowerRing.isDPMorphism_extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat` says that f is a divided power morphism for it.

In the first case δ is the divided power structure on the zero ideal. For I = (x), the operations send b · f(x) to bⁿ · f(γₙ(x)), well defined because γₙ(x) is a multiple of x in positive degree. In the flat case an element of `I.map f` is written as a B-combination of images of elements of I, and the n-th operation is the n-th coefficient of the product of the divided power exponential series; by the equational criterion for flatness every relation among the f(xᵢ) comes from one over A, which makes that coefficient independent of the presentation. The axioms are then verified with `DividedPowers.exists_dividedPowers_of_axioms_on_generators`, the product and composition rules on the generators f(x), x ∈ I.

The module docstring also lists uniqueness of an extension among the results; the file does not contain it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07H0](https://stacks.math.columbia.edu/tag/07H0) | `Extends` |  |
| [07H1](https://stacks.math.columbia.edu/tag/07H1) | `DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat` | existence |
| [07H1](https://stacks.math.columbia.edu/tag/07H1) | `DividedPowerRing.isDPMorphism_extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat` | existence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/Extend/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 65 declarations of the source file 64 are kept. The 1 left out are not needed by the results for which the extract is made: `DividedPowers.existsUnique_extension`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
