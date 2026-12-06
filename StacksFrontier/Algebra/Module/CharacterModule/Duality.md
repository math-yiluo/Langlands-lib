# Exactness of character duality

Module `StacksFrontier.Algebra.Module.CharacterModule.Duality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R : Type u` be a commutative ring and `f : A →ₗ[R] B`, `g : B →ₗ[R] C` linear maps between `R`-modules in `Type u` with `Function.Exact f g`. `CharacterModule.dual_exact` proves `Function.Exact (dual g) (dual f)`, where `dual` is Mathlib's dual map on character modules `CharacterModule M = M →+ AddCircle (1 : ℚ)`. A character of `B` vanishing on the image of `f` factors through the range of `g`, and extends to an additive character of `C` because `ℚ/ℤ` is divisible, hence injective by Baer's criterion. Conversely, the dual of `g` followed by the dual of `f` is zero because `g ∘ f = 0`.

The module docstring also announces the character-dual functor, its exactness and the injectivity of evaluation into the double dual; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/CharacterModule/Duality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
