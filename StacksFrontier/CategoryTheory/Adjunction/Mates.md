# Changing an adjunction in a mate

Module `StacksFrontier.CategoryTheory.Adjunction.Mates`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If two adjunctions `L₁ ⊣ R` and `L₂ ⊣ R` have the same right adjoint, their left adjoints are canonically isomorphic (Mathlib's `Adjunction.leftAdjointUniq`). `conjugateEquiv_leftAdjointUniq_hom`: the conjugate of this comparison is the identity of `R`. `mateEquiv_symm_congr_left` and `mateEquiv_symm_congr_right`: replacing the left-hand, respectively right-hand, adjunction in the inverse mates correspondence by another adjunction with the same right adjoint changes the mate by whiskering with the canonical isomorphism of the two left adjoints.

The two formulas show which way the comparison runs on the left and on the right of the square. The first result is the triangle identity; the two formulas are proved by applying the mates equivalence to both sides and using its compatibility with composition by a conjugate. The module docstring also announces results for right adjoints that are only isomorphic, on transposition through hom-set bijections, on counit squares and on invertibility along them; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Adjunction/Mates.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 3 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
