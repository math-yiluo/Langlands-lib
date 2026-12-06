# Derived Hom and Matlis duality on finite-length modules

Module `StacksFrontier.RingTheory.Dualizing.FiniteLengthMatlisDuality.MatlisComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Dualizing.derivedHomFiniteLengthIsoMatlisDual` (Tag 0A7Q): let `A` be a Noetherian local ring, `K` a normalized dualizing complex, and `i : κ ⟶ E` an injective hull of the residue field `κ` (lifted to the module universe `max v u`). Then there exists a natural isomorphism, on finite-length modules, between `derivedHomFiniteLengthFunctor A K` (`N ↦ RHom_A(N, K)`) and `matlisDualFiniteLengthFunctor A E` (`N ↦ Hom_A(N, E)` in degree zero).

The other declarations are private. Matlis duality is a contravariant `A`-linear self-equivalence of finite-length modules (`matlisDualFiniteLengthHeartFunctor_isEquivalence`): a finite-length module is a module over an Artinian quotient `A/𝔪^{n+1}`, where `Hom_A(-, E)` is computed by the `𝔪^{n+1}`-torsion of `E` and evaluation into the double dual is bijective. Degree-zero cohomology of derived Hom is another such equivalence, `derivedHomFiniteLengthHeartFunctor`. Their composite is an `A`-linear self-equivalence of the category of finite-length modules, hence isomorphic to the identity (`finiteLengthEquivalenceIsoIdentity`, transported through `ULift A`); with Matlis biduality this gives `derivedHomFiniteLengthHeartIsoMatlis`. Since derived Hom of a finite-length module is concentrated in degree zero, the comparison of the degree-zero functors yields the stated one. The derived category is taken at the standard model.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7Q](https://stacks.math.columbia.edu/tag/0A7Q) | `derivedHomFiniteLengthIsoMatlisDual` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 IV 5.1 | `matlisDualFiniteLengthHeartFunctor_isEquivalence` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/FiniteLengthMatlisDuality/MatlisComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 34 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.finiteLength_hom_factors_through_maximalIdealPowerTorsion`, `Dualizing.matlisDualFiniteLengthFunctor_eq_singleHeart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
