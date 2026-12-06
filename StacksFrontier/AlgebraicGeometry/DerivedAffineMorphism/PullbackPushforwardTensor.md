# Affine projection formula in degree zero and derived pullback of a module

Module `StacksFrontier.AlgebraicGeometry.DerivedAffineMorphism.PullbackPushforwardTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism `f : X ⟶ S` and a quasi-coherent module `H` on `S`, `pushforwardStructureSheafTensorIso` identifies `f_*𝒪_X ⊗ H` with `f_* f^*H`. It applies the projection formula for quasi-coherent modules to `𝒪_X` and cancels the unit tensor factor. The base need not be affine.

For an arbitrary morphism, `derivedPullbackSingleIsoOfFlat` identifies derived pullback of a flat module placed in degree zero with its ordinary pullback placed in degree zero. The single-degree complex is K-flat, so it computes its own derived pullback. The related `derivedPullbackSingleIsoOfExact` applies to any module when ordinary pullback preserves finite limits, since pullback already preserves finite colimits. Exactness then identifies derived pullback with the functor induced by termwise pullback. Both use `Stacks.Duality.derivedPullback` in the locally small model of the derived categories. These statements are separate module and degree-zero comparisons, not an unbounded derived projection formula; the isomorphisms Rf_*((f^*H)[0]) ≅ (f_*𝒪_X ⊗ H)[0] and Rf_*Lf^*(H[0]) ≅ (f_*𝒪_X ⊗ H)[0] that the module docstring lists are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 11.1 | `pushforwardStructureSheafTensorIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PullbackPushforwardTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.DerivedAffinePushforward.derivedPushforwardDerivedPullbackTensorIso`, `Stacks.AlgebraicGeometry.DerivedAffinePushforward.derivedPushforwardDerivedPullbackTensorIsoOfExact`, `Stacks.AlgebraicGeometry.DerivedAffinePushforward.derivedPushforwardPullbackTensorIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
