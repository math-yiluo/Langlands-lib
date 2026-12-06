# Quotients of finite sums of twisting sheaves

Module `StacksFrontier.AlgebraicGeometry.ProjTwistQuotient.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isInvertibleModule_twistingSheaf_of_adjoin_degree_one` shows that the twists on Proj are invertible when the ring is generated in degree one over its degree-zero part.

The quotient result has separate hypotheses: 𝒪(1) is invertible, its integer tensor powers are identified with the corresponding twisting sheaves, and it satisfies the property that finite-type quasi-coherent sheaves are quotients of finite sums of its negative tensor powers. Under those hypotheses, `exists_epi_coproduct_twistingSheaf_of_isQuotientOfNegativeTwists` replaces the tensor powers in the given finite direct sum with twists and obtains an epimorphism. `exists_epi_coproduct_twistingSheaf_of_isCoherent` applies the same argument to any coherent module sheaf, which is quasi-coherent and of finite type.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.6.1 | `isInvertibleModule_twistingSheaf_of_adjoin_degree_one` |  |
| EGA | II 3.2.5 | `isInvertibleModule_twistingSheaf_of_adjoin_degree_one` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistQuotient/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Tag0B5QAmpleRoute.modules_eq_sheafOfModules_projRingSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
