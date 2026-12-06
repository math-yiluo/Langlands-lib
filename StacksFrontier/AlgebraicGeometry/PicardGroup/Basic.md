# Tensor operations on invertible sheaves

Module `StacksFrontier.AlgebraicGeometry.PicardGroup.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings 𝒪 on a site, `InvertibleModules` is the full subcategory of invertible module sheaves. With weak sheafification for abelian groups and the stated locally bijective hypothesis, `picardTensorObj`, `picardUnitObj` and `picardInvObj` construct tensor products, the structure sheaf, and the inverse tensor power as objects of this subcategory.

The tensor respects isomorphisms. The file defines its associator, left and right unitors, and symmetry using the corresponding sheaf tensor isomorphisms. `picardInvTensorIso` identifies L⁻¹ ⊗ L with the unit by the consecutive-power comparison at exponent −1. `tensorInverseUniqueIso` compares two candidate inverses using the unitors, associativity and symmetry. These are object-level ingredients for Tag 01CX; the module docstring announces the Picard group of isomorphism classes and its group law, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicardGroup/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 11 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
