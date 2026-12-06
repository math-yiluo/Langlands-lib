# Tor amplitude and finite Tor dimension under affine sheafification

Module `StacksFrontier.AlgebraicGeometry.DerivedTildeTorAmplitude`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and an object of `D(R)`, `hasTorAmplitude_tilde_iff` identifies Tor amplitude in an integer interval with the same amplitude of its derived associated sheaf on `Spec R`. Quantifying over the interval gives `hasFiniteTorDimension_tilde_iff`. These are the two clauses of Tag 08E9. Both derived categories are taken at the standard model, and both sides use the canonical derived tensor products.

The isomorphism `tildeTensorRowIso` identifies the termwise sheafification of a complex tensored with a module with the corresponding tensor complex of sheaves. `hasTorAmplitudeCanonical_of_tilde_tests` derives the module-side amplitude from vanishing against the associated sheaves Ñ of modules only: the test Ñ = R̃ bounds the object above, so it is represented by a bounded above complex P of projective modules; P̃ is K-flat, so the derived tensor product with Ñ is the associated sheaf of the termwise tensor complex P ⊗ N, and the associated-sheaf functor is exact and reflects zero objects. In the other direction the ring amplitude condition yields a flat representative with terms in the given interval. Its sheafification supplies the corresponding flat representative and thus gives the sheaf amplitude for arbitrary sheaf tests, not only quasi-coherent ones. The equivalence with quasi-coherent tests alone listed in the module docstring is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08E9](https://stacks.math.columbia.edu/tag/08E9) | `hasTorAmplitude_tilde_iff` | part (1) |
| [08E9](https://stacks.math.columbia.edu/tag/08E9) | `hasFiniteTorDimension_tilde_iff` | part (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTildeTorAmplitude.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hasTorAmplitude_tilde_iff_tilde_tests`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
