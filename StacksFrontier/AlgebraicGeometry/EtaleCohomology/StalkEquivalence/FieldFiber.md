# The residue-field point of the spectrum of a field

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field K and a point x of Spec K, `isIso_fromSpecResidueField_of_field` proves that the canonical morphism Spec κ(x) ⟶ Spec K is an isomorphism. The proof reduces to the unique point and takes the ring map h : κ(x) ⟶ K from the residue-field factorization of the identity, with Spec h followed by the canonical morphism equal to the identity. The ring map ψ : K ⟶ κ(x) underlying the canonical morphism satisfies ψ ≫ h = 𝟙, so h is surjective, and it is injective because its source is a field. Hence Spec h is an isomorphism and so is the canonical morphism.

The results on the fibre of a geometric point of Spec K and the Galois action on it that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/StalkEquivalence/FieldFiber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
