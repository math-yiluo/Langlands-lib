# Naturality after inverting isomorphisms in a square

Module `StacksFrontier.CategoryTheory.IsoNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a commuting square has two parallel edges that are isomorphisms, the equation can instead be written with their inverses. For isomorphisms `e : A ≅ B`, `e' : A' ≅ B'` and morphisms `f : A ⟶ A'`, `g : B ⟶ B'`, `CategoryTheory.iso_inv_naturality` derives `g ≫ e'.inv = e.inv ≫ f` from `f ≫ e'.hom = e.hom ≫ g`. It is Mathlib's `CategoryTheory.CommSq.horiz_inv` written as an equality of composites.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/IsoNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
