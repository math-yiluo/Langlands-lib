# Right derivation via cochain and homotopy categories

Module `StacksFrontier.CategoryTheory.Functor.Derived.LocalizationLeftKanExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isLeftKanExtension_of_isIso_of_isLocalization`: if `L : C ⥤ D` is a localization and `α : F ⟶ L ⋙ G` is invertible, then `G` is a left Kan extension of `F` along `L`; this is read off Mathlib's `isRightDerivedFunctor_of_inverts`.

Let `𝒜` be abelian with a derived category. For functors `F₀` on cochain complexes, `F₁` on the homotopy category and `G` on the derived category, and for `α : F₀ ⟶ quotient ⋙ F₁` and `β : F₁ ⟶ Qh ⋙ G`, `cochainRightDerivedUnit α β : F₀ ⟶ Q ⋙ G` is the composite of `α`, `β` and the identification of `quotient ⋙ Qh` with `Q`; `cochainRightDerivedUnit_app` gives its components, and `isIso_cochainRightDerivedUnit_app` shows it is invertible at a complex where both components are. `isRightDerivedFunctor_cochainRightDerivedUnit`: if `α` is invertible and `G` is a right derived functor of `F₁` via `β` relative to the quasi-isomorphisms of the homotopy category, then `G` with this unit is a right derived functor of `F₀` relative to the quasi-isomorphisms of cochain complexes. The proof applies the first result to the homotopy quotient and composes the left Kan extensions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/LocalizationLeftKanExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
