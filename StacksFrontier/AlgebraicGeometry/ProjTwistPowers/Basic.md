# Integer tensor powers of the degree-one twist

Module `StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On Proj of a ring generated in degree one over degree zero, tensoring by 𝒪(1) (`twistRight`) is an equivalence (`isEquivalence_twistRight`). The multiplication map from 𝒪(n) tensored by 𝒪(1) to 𝒪(n+1) is an isomorphism (`twistMulIso`). The tensor powers of 𝒪(1) satisfy the same successor law (`twistPowSuccIso`).

`nonempty_iso_of_shift` compares two integer-indexed families with the same fully faithful successor functor: an isomorphism in one degree propagates forward by applying the functor and backward by lifting an isomorphism along it. Applying this at degree one gives `tensorPowModuleIsoTwistingSheaf`, an isomorphism between the n-th tensor power of 𝒪(1) and 𝒪(n) for every integer n, including negative degrees (`nonempty_tensorPowModule_iso_twistingSheaf` gives its existence; `htw_of_adjoin` restates it).

The tensor powers are `Stacks.Ample.tensorPowModule`, which takes invertibility of 𝒪(1) as an instance argument; the statements about them carry that instance besides the generation hypothesis. The module docstring also announces 𝒪_X ≅ 𝒪(0) and the Tag 0B5Q statements with this identification supplied; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.5.10 | `twistRight` | (2.5.10.2), special case |
| EGA | II 3.2.5 | `isEquivalence_twistRight` | special case |
| EGA | II 2.5.14 | `twistMulIso` | special case |
| EGA | II 2.5.14 | `nonempty_tensorPowModule_iso_twistingSheaf` | (2.5.14.2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistPowers/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 10 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistPowers.exists_epi_coproduct_twistingSheaf_of_isCoherent_of_adjoin`, `Stacks.AlgebraicGeometry.ProjTwistPowers.exists_epi_coproduct_twistingSheaf_of_isQuotientOfNegativeTwists_of_adjoin`, `Stacks.AlgebraicGeometry.ProjTwistPowers.unitModuleIsoTwistingSheafZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
