# Cokernel identifications and short exact sequences for zero schemes

Module `StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category, `exists_cokernelIso_of_shortExact` identifies the last term of a short exact sequence with the cokernel of its first map, compatibly with the quotient map. Conversely, if the first map is monic, `exists_cokernelIso_iff_shortExact` uses the universal cokernel sequence to read such an identification as short exactness.

For a module L on a scheme X, a global section s, and the closed immersion i : Z → X of an ideal sheaf, `exists_cokernelIso_iff_shortExact_of_mono` applies the equivalence with first map s : 𝒪_X → L, assumed monic, and second map the unit L → i_* i^* L. `exists_cokernelIso_iff_shortExact_of_isRegularSection` states the monicity hypothesis as regularity of s (`StacksIsRegularSection`). With L invertible, s regular and Z = Z(s), `cokernelIso_zeroScheme_iff_shortExact` and `shortExact_of_isRegularSection_zeroScheme` specialize the criterion. The latter takes the cokernel identification as a hypothesis; it does not produce that identification.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
