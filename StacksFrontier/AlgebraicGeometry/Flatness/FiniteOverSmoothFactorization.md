# Transport of pure transcendence along field isomorphisms

Module `StacksFrontier.AlgebraicGeometry.Flatness.FiniteOverSmoothFactorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`purelyTranscendental_of_ringEquiv_base` takes `e : k' ≃+* k` with `algebraMap k' K a = algebraMap k K (e a)` for all `a`, and shows that if K is purely transcendental over k, it is so over k'; the same algebraically independent generating set works over k'. `purelyTranscendental_of_ringEquiv` does the same along `e : k' ≃+* k` and `E : K ≃+* K'` compatible with the algebra maps, reducing to the first result.

`purelyTranscendental_of_factorisation`, with all fields in one universe u, concludes that L is purely transcendental over k when `algebraMap k L` equals c ∘ m ∘ b for bijective ring maps b : k → E₁, c : E₂ → L and a ring map m : E₁ → E₂ that isomorphisms E₁ ≃ k₁, E₂ ≃ L₁ identify with the algebra map of a purely transcendental extension L₁ of k₁. The compatibility equations are hypotheses; isomorphism of the fields as abstract rings is not enough.

The residue-field comparison announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/FiniteOverSmoothFactorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Flatness.residueFieldIso_square`, `Stacks.Flatness.residueFieldIso_square'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
