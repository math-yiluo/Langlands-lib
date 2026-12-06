# Evaluation into an iterated Hom complex

Module `StacksFrontier.Homology.HomComplex.Evaluation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, for integer-indexed cochain complexes K, J, I of R-modules in the universe of R, `chainEvaluation` is the morphism of complexes from the total tensor Hom(J,I)⊗K to Hom(Hom(K,J),I), where Hom is the library's R-module-valued Hom complex `CochainComplex.HomComplexR`. The formula `chainEvaluation_tmul` takes a homogeneous cochain φ and an element k in degree s and sends a cochain ψ to φ(ψ(k)) in the matching degrees, with sign (−1)^(s−as), where a is the degree of ψ(k). The signs make the component formulas compatible with the cochain differentials. On modules, `tensorHomEvaluation` sends f ⊗ k to g ↦ f(g(k)) (`tensorHomEvaluation_tmul`).

The map is invertible if K is bounded and termwise finite projective (`chainEvaluation_isIso_of_bounded`, for arbitrary J and I). Another sufficient condition is a termwise finite projective K bounded above, J bounded below, and I bounded above (`chainEvaluation_isIso_of_boundedAbove_boundedBelow`); bounds are the classes `IsStrictlyGE` and `IsStrictlyLE`. In both cases only finitely many K degrees contribute in each total degree, so the finite-projective module comparison applies degreewise and the inverse is the sum of the inverse evaluations over those degrees.

The module docstring also announces bijectivity of the module-level map, naturality in the three complexes and a comparison of Koszul signs; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A60](https://stacks.math.columbia.edu/tag/0A60) | `chainEvaluation` |  |
| [0A60](https://stacks.math.columbia.edu/tag/0A60) | `chainEvaluation_tmul` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Evaluation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 43 declarations of the source file 36 are kept. The 7 left out are not needed by the results for which the extract is made: `ChainEvaluation.chainEvaluation_natural_I`, `ChainEvaluation.chainEvaluation_natural_J`, `ChainEvaluation.chainEvaluation_natural_K`, `ChainEvaluation.homComplex_braiding_sign_eq_evaluation_sign`, `ChainEvaluation.tensorHomEvaluation_bijective`, `ChainEvaluation.ιTensorObj_comp_whiskerLeft`, `ChainEvaluation.ιTensorObj_comp_whiskerRight`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
