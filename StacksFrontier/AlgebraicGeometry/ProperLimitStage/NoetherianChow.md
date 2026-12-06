# Descent of properness from a limit over a Noetherian stage

Module `StacksFrontier.AlgebraicGeometry.ProperLimitStage.NoetherianChow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be an essentially small cofiltered diagram of schemes with affine transition morphisms and a chosen limit cone, let `S₀ = D(i₀)`, and consider `f₀ : X₀ → Y₀` over `S₀`. Assume `S₀, X₀` are quasi-compact and quasi-separated, `Y₀` is quasi-separated and Noetherian, and `f₀` is separated and locally of finite type. If the base change of `f₀` to the limit is proper, `AlgebraicGeometry.exists_isProper_baseChange_of_isLimit_of_isNoetherian` gives an arrow `i → i₀` such that the base change to `D(i)` is proper. The proof applies `exists_isProper_baseChange_of_isLimit_of_hasChowModification`, supplying its Chow hypothesis by `hasChowModification` (Chow's lemma over the Noetherian `Y₀`, Stacks, Tag 0200). The Noetherian and separated hypotheses are part of the statement.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperLimitStage/NoetherianChow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
