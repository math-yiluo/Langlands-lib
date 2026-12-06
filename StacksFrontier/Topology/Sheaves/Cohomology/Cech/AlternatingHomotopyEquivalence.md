# The alternating Čech complex is homotopy equivalent to the Čech complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingHomotopyEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be a linearly ordered set, U : I → Opens X a family of opens of a topological space and F a presheaf of abelian groups on X; the family need not be a covering.

`cechComparisonProjection U F` is the endomorphism c ∘ π of the Čech complex `cechComplex U F`, where π restricts a cochain to strictly increasing tuples and c extends an ordered cochain by signed sorting; it commutes with the differentials by `c_chainMap`. `cechComparisonProjection_homotopic_id` gives a homotopy between c ∘ π and the identity, stated as `Nonempty (Homotopy …)`. Its components are the operator `cochainHomotopy` of `StacksFrontier.Topology.Sheaves.Cohomology.Cech.ChainHomotopy`, and the homotopy identity is `cochainHomotopy_identity` there, with `comparison_zero` in degree 0.

`alternatingCechInclusion_homotopyEquivalence` proves that the inclusion `alternatingCechInclusion U G` of the alternating Čech complex into the Čech complex lies in `HomologicalComplex.homotopyEquivalences`. The homotopy inverse is c ∘ π corestricted to the alternating cochains; the composite on the alternating complex is the identity by `c_pi_of_isAlternating`, and the other composite is homotopic to the identity by the theorem above.

## Watch for

- The homotopy equivalence is stated for presheaves G with values in `Ab.{max v w}`, where `I : Type v`, so the coefficient universe must contain that of I; the homotopy to the identity holds for coefficients in any universe.
- Both results concern the explicit complexes `cechComplex` and `alternatingCechComplex`; the comparison isomorphism with Mathlib's `CategoryTheory.cechComplexFunctor` that the module docstring refers to is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01FM](https://stacks.math.columbia.edu/tag/01FM) | `cechComparisonProjection_homotopic_id` | c after projection is homotopic to the identity |
| [01FM](https://stacks.math.columbia.edu/tag/01FM) | `alternatingCechInclusion_homotopyEquivalence` | the canonical inclusion is a homotopy equivalence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Cech/AlternatingHomotopyEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
