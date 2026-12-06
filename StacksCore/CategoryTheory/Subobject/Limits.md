# Images, kernels and the image functor on subobjects

Module `StacksCore.CategoryTheory.Subobject.Limits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Write `f(–)` for the direct image `Subobject.exists f` and `f⁻¹(–)` for pullback on subobjects.

- With images, `Subobject.stacks_exists_obj_top` gives `f(⊤) = Im f` by representing `⊤` by the identity. With pullbacks as well, `Subobject.imageSubobject_comp_eq_exists` gives `Im(x ≫ f) = f(Im x)` by functoriality.
- With zero morphisms, a zero object, images and a kernel of `f`, `Subobject.exists_kernelSubobject` gives `f(Ker f) = ⊥` by taking the image of the zero composite. If pullbacks also exist, adjunction gives `Ker f ≤ f⁻¹(Y')` for every subobject `Y'` (`Subobject.kernelSubobject_le_pullback`); the kernel property gives `f⁻¹(⊥) = Ker f` (`Subobject.pullback_bot`).
- In a balanced category with images, `Subobject.imageSubobject_eq_top_of_epi` gives `Im f = ⊤` for an epimorphism because its image inclusion is also epi. With zero morphisms, a zero object and a kernel, `Subobject.kernelSubobject_eq_bot_of_mono` gives `Ker f = ⊥` for a monomorphism because its kernel inclusion is zero.

The module docstring also announces a criterion for (m ∘ e)(X') = Im(m ∘ e) ⊓ Z' for a strong epi–mono composite and lemmas on the direct image along an isomorphism; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Subobject/Limits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `CategoryTheory.Subobject.exists_comp_eq_inf_iff`, `CategoryTheory.Subobject.exists_obj_eq_exists_obj_iff_of_mono`, `CategoryTheory.Subobject.exists_obj_inf_of_isIso`, `CategoryTheory.Subobject.exists_obj_top_of_isIso`, `CategoryTheory.Subobject.imageSubobject_iso_comp'`, `CategoryTheory.Subobject.pullback_imageSubobject_eq_top`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Subobject.exists_obj_top` is `CategoryTheory.Subobject.stacks_exists_obj_top` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
