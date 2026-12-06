# Scheme-theoretic inverse image preserves products of ideals

Module `StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism f : Y → X, the inverse image of a product of ideal sheaves is the product of their inverse images, `(I * J).comap f = I.comap f * J.comap f` (`Stacks.IdealSheaf.comap_mul`). The same holds for every natural power (`Stacks.IdealSheaf.comap_pow`). No flatness assumption is imposed. Around each point of Y one can choose an affine neighborhood mapping into an affine open of X (`Stacks.IdealSheaf.exists_affineOpens_le_preimage`). On these pairs of affine opens the inverse image is extension of an ordinary ideal, which preserves products and powers. Equality on this cover gives equality of ideal sheaves.

The module docstring also announces finite products, nilpotence of inverse images and base change of square-zero or nilpotent closed immersions; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/IdealSheafComapMul.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 4 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.IdealSheaf.comap_finset_prod`, `Stacks.IdealSheaf.isNilpotent_comap`, `Stacks.IdealSheaf.isNilpotent_ker_pullback_fst`, `Stacks.IdealSheaf.isNilpotent_ker_pullback_snd`, `Stacks.IdealSheaf.ker_pullback_fst_pow`, `Stacks.IdealSheaf.ker_pullback_fst_pow_eq_bot`, `Stacks.IdealSheaf.ker_pullback_fst_sq_eq_bot`, `Stacks.IdealSheaf.ker_pullback_snd`, `Stacks.IdealSheaf.ker_pullback_snd_pow_eq_bot`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
