# Coextension as Hom out of the target ring in degree zero

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomothety.CoextendDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : A →+* B` be a homomorphism of commutative rings.

- `Dualizing.targetAsModule`: `B` (universe-lifted) as an `A`-module by restriction of scalars along `f`.
- `Dualizing.coextendScalarsHomLinearEquiv`: for an `A`-module `M`, the coextension `Hom_A(B, M)` restricted back to `A` is `A`-linearly the module of `A`-linear maps `targetAsModule f → M`. The two `A`-actions agree because `B` is commutative.
- `Dualizing.cochainFromSingleLinearEquiv`: degree-`n` cochains out of a module `P` placed in degree 0 into a complex `I` are the `A`-linear maps `P → Iⁿ`.
- `Dualizing.coextendComplexIsoHomComplexSingle`: for a complex `I` of `A`-modules, degreewise coextension `Hom_A(B, I)`, restricted to `A`, is isomorphic to the Hom complex `Hom^•_A(B[0], I)`. In each degree both sides are `Hom_A(B, Iⁿ)`, and both differentials are postcomposition with the differential of `I`; no sign appears because `B[0]` has zero differential.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomothety/CoextendDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.cochainFromSingleLinearEquiv_symm_apply`, `Dualizing.coextendScalarsHomLinearEquiv_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
