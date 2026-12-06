# Rationality of the completed local surface singularity

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.CompletionDefinesRationalSingularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a two-dimensional local normal Nagata domain defining a rational singularity whose 𝔪-adic completion `A^` is a normal domain. `definesRationalSingularity_adicCompletion_maximalIdeal` proves that `A^` defines a rational singularity (clause (1) of Stacks Tag 0BG7), under two hypotheses: `h081S`, the strict-transform condition of Tag 081S for every modification of `Spec(A^)` over its punctured spectrum, and `CompletionVanishingDescends A`. The latter is a property defined in the file, standing for flat base change of H¹ along `A → A^` (Tag 02KH) followed by the Leray injection of Tag 0AXF: for normal modifications `X → Spec(A)` and `Y → Spec(A^)` with the base change of `X` to `Spec(A^)` dominating `Y`, H¹(X, 𝒪_X) = 0 forces H¹(Y, 𝒪_Y) = 0.

Proof: a normal modification `Y → Spec(A^)` is dominated by the base change of an admissible blowup `X → Spec(A)`, which is a modification (`isModification_of_isAdmissibleBlowup_puncturedSpectrum`, using that the punctured spectrum is nonempty, `nonempty_coe_puncturedSpectrum`). Its normalization is a normal modification of `Spec(A)`, so H¹ of its structure sheaf vanishes by rationality of `A`, and `CompletionVanishingDescends` carries this to `Y`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/CompletionDefinesRationalSingularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
