# The first-jet criterion for smooth specialized divisors

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniJacobianDivisor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be smooth over an algebraically closed field k. At the image of a closed point of the universal divisor restricted over a parameter open W, the residue field of the parameter space is k (`surjective_algebraMap_residueFieldParameterBase`), hence perfect (`perfectField_residueFieldParameterBase`). There the value of a form of the matrix is its value on a coordinate tuple `c` over k (`coeffMap_ne_zero_of_mem_basicOpen`). If the matrix has the kernel of the evaluation, a nonzero value means that the germ at x of the section `constCoeffSection c = Σᵢ cᵢ ψ(vᵢ)` lies outside `𝔪_x²L_x` (`notMem_maximalSqSmul_constCoeffSection`).

Since every local ring of X is regular (`isRegularLocalRing_stalk_of_smooth`), the zero scheme of that section has regular local ring at that point; `isRegularLocalRing_stalk_residueCoordDivisor` transports this to the divisor of the residue coordinates, whose base change to X is an isomorphism (`isIso_baseChangeToX`). Perfectness of the parameter residue field upgrades regularity to smoothness, supplying `jacobianAtDivisor` for the standing basis up to reindexing. With X also quasi-compact and a generating basis defining an immersion, `forGeneral_smooth_specializedDivisor_of_generates_pointwise_of_basis` combines this with the flat-open and dimension arguments. The conclusion is smoothness of specialized zero schemes for general parameters, not for every member. The module docstring also lists versions of this result with dimension data assumed or with hypothesis (3) at the standing basis; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.5.8 | `isRegularLocalRing_stalk_of_smooth` | (iii), special case |
| SGA | 1 II 3.1 | `isRegularLocalRing_stalk_of_smooth` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniJacobianDivisor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 20 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.appTop_universalDivisorToBaseOver`, `Stacks.Bertini.FamilyDivisors.forGeneral_smooth_specializedDivisor_of_generates`, `Stacks.Bertini.FamilyDivisors.forGeneral_smooth_specializedDivisor_of_generates_of_basis`, `Stacks.Bertini.FamilyDivisors.forGeneral_smooth_specializedDivisor_of_generates_pointwise`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
