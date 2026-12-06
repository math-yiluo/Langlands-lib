# A nonzero finite module surjects onto the residue field

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.PullbackSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonzero finite module over a commutative local ring, there is a surjective linear map to the residue field (`Stacks.Support.exists_surjective_toResidueField`). Nakayama's lemma makes the residue-field vector space obtained by base change nonzero. A coordinate functional for a basis gives a nonzero map to the residue field, and composing with the reduction `m ↦ 1 ⊗ m` gives a linear map with a nonzero value, which is surjective after rescaling. The module docstring also announces base change and sheaf-theoretic statements; the file does not hold them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/PullbackSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Support.exists_surjective_stalk_toResidueField`, `Stacks.Support.maximalIdeal_smul_top_ne_top_of_isLocalHom`, `Stacks.Support.nontrivial_of_nontrivial_tensorProduct`, `Stacks.Support.nontrivial_tensorProduct_of_isLocalHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
