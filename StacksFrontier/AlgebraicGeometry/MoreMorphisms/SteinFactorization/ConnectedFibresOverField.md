# Affineness of relative normalization over an affine base

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibresOverField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated map g : X → S with S affine, `Stacks.SteinFactorization.isAffine_normalization_of_isAffine` gives affineness of the relative normalization of S in X. Its structure morphism to S is integral, hence affine; an affine morphism to an affine scheme has affine source. No properness or field assumption is needed. It is an instance.

The module docstring announces results on a proper morphism to the spectrum of a field (the normalization as `Spec Γ(X, ⊤)` and geometric connectedness of its fibres); they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/ConnectedFibresOverField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SteinFactorization.geometricallyConnected_toNormalization_over_field`, `Stacks.SteinFactorization.isIso_appTop_toNormalization`, `Stacks.SteinFactorization.normalizationIsoSpecΓ`, `Stacks.SteinFactorization.toNormalization_normalizationIsoSpecΓ_hom`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
