# Maximal-ideal-power torsion and the sequence of Ext groups

Module `StacksFrontier.RingTheory.Dualizing.MaximalIdealPowerTorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative local ring `(A, 𝔪)`, `maximalIdealPowerTorsion` is the submodule `T = {x ∈ M | 𝔪ⁿ x = 0 for some n}`, and `quotientMaximalIdealPowerTorsion` is `Q = M/T`. `torsionShortComplex_shortExact` proves exactness for `0 → T → M → Q → 0`.

If `A` is Noetherian and `M` finite, `isFiniteLength_maximalIdealPowerTorsion` proves finite length of `T`, using finite generation and power torsion. `depth_quotientMaximalIdealPowerTorsion_pos` shows positive depth of `Q`: removing all power torsion rules out the maximal ideal as an associated prime, and prime avoidance gives a regular element. `supportDim_quotientMaximalIdealPowerTorsion` proves that `Q` has the same support dimension as `M` provided that dimension is positive; the torsion has support dimension at most zero.

For any derived object `ω`, `extComparison` and `extRestriction` are precomposition at `Q ← M ← T` in each integer degree, and `extBoundary` goes from `Ext^0_A(T, ω)` to `Ext^1_A(Q, ω)`, with modules viewed in degree zero. The two exactness lemmas `exact_extComparison_extRestriction` and `exact_extRestriction_extBoundary` apply contravariant Hom to the triangle of the short exact sequence. `NaturalMatlisExtComparison` specifies an additive equivalence of degree-zero Ext with `Hom_A(-, E)` on finite-length modules natural for precomposition. Given such data, `exact_extComparison_matlisRestriction` and `exact_matlisRestriction_boundary` transport the two exactness statements across the equivalence for `T`.

The module docstring also announces that the torsion is nonzero when `M` is nonzero of depth zero; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/MaximalIdealPowerTorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 29 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.nontrivial_maximalIdealPowerTorsion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
