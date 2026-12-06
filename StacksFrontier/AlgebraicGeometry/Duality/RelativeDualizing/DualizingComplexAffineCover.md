# Checking dualizingness on an affine cover

Module `StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexAffineCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be locally Noetherian and K an object of D(𝒪_X). The theorem `isDualizingComplex_of_affineOpenCover` starts with affine opens covering X, each with a ring-level dualizing model for the restriction of K. It assumes two stability properties: such a model persists on every basic open of an affine open with a model, and it can be recovered on an affine open from models on finitely many basic opens whose defining sections generate the unit ideal.

Affine communication then gives a model on every affine open, which is the scheme-level dualizing condition. This is the reduction (2) ⟹ (1) of Tag 0A86; the two stability properties are hypotheses here, not results of this file. The converse implication and the derived affine dictionary that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexAffineCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AffineTilde.tildeRestrictDerivedIso`, `Stacks.Duality.exists_affineOpenCover_hasDualizingModelOn`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
