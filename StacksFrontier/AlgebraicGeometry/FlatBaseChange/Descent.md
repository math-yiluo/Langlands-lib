# Finite affine refinements of fpqc coverings of an affine scheme

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChange.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme `S`, `Stacks.AlgebraicGeometry.FlatBaseChange.exists_finite_affine_refinement` refines an fpqc covering by a finite affine cover of flat morphisms, with refinement maps open immersions. This uses quasi-compactness of the original covering and compactness of `S`.

For such a flat affine cover `𝒱` of `S` with finitely many members and index type small in the scheme universe, `Stacks.AlgebraicGeometry.FlatBaseChange.affine_sigmaDesc_fpqc` proves that the canonical map from their coproduct to `S` is flat, surjective and quasi-compact. Flatness holds on the summands, surjectivity follows because they cover, and their finite coproduct is affine. The descent of finite type along fpqc coverings (Tag 05AZ), its affine case and its locality on an open cover, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChange/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 2 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
