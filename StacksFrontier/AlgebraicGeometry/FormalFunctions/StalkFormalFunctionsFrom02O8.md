# Formal functions and extension of fiber idempotents

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.StalkFormalFunctionsFrom02O8`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ Y proper with Y locally Noetherian and y ∈ Y, `isFormalFunctionsStalk_of_02O8` proves `IsFormalFunctionsStalk f y`, the degree-zero comparison of the theorem on formal functions at the stalk, assuming as the hypothesis `h02O8` that the cohomology systems of ideal powers are Rees finite for every proper scheme over a Noetherian ring of the same universe and every coherent module. It identifies (f_*𝒪_X)_y with the global sections of the base change X' = X ×_Y Spec 𝒪_{Y,y} (through the bijective stalk base-change comparison), and the degree-zero cohomology of the quotients of 𝒪_{X'} by the powers of 𝔪_y𝒪_{X'} with the functions on the infinitesimal neighbourhoods X_n, compatibly with the transition maps. This transports the uniform kernel and image bounds of the affine theorem to the two bounds required at the stalk; `map_mem_pow_smul_top` (a linear map sends J^m M into J^m N) moves the kernel bound.

The theorem `isReesFinite_cohomologyIdealPowerSystem` supplies that hypothesis, by the Rees cohomology finiteness theorem and the comparison of coherence predicates. The conditional extension theorem `extendsOverNeighbourhood_of_02O8` then yields `extendsOverNeighbourhood_of_isLocallyNoetherian`: for proper f with locally Noetherian target, each idempotent global function on the fibre X_y is the restriction of a function over the inverse image of some open neighbourhood of y. The case of a target that is not locally Noetherian is not treated.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 3.3.2 | `isReesFinite_cohomologyIdealPowerSystem` |  |
| EGA | III 4.1.7.7 | `isReesFinite_cohomologyIdealPowerSystem` |  |
| SGA | 2 XII 5.8 | `isReesFinite_cohomologyIdealPowerSystem` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/StalkFormalFunctionsFrom02O8.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 34 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FormalFunctions.isFormalFunctionsStalk_of_isProper`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
