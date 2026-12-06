# Tensoring a finitely presented module with a product

Module `StacksFrontier.RingTheory.TensorProduct.TensorPi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `S` a commutative `R`-algebra, `N` a finitely presented `R`-module with a compatible `S`-module structure, and `M` a family of `R`-modules over an arbitrary index type, all in one universe. `TensorProduct.bijective_piRightHom_of_finitePresentation` proves that the canonical map `N ⊗[R] (∀ i, M i) → ∀ i, N ⊗[R] M i` is bijective. By `TensorProduct.piRightHom_apply_eq_of_tower` this `S`-linear map has the same underlying function as the `R`-linear one, so Mathlib's finite-presentation criterion gives bijectivity. `TensorProduct.piRightOfFinitePresentation` is the resulting `S`-linear equivalence; it sends `n ⊗ m` to the family `n ⊗ m i` (`TensorProduct.piRightOfFinitePresentation_tmul`).

The module docstring also announces the same equivalence for algebras; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/TensorProduct/TensorPi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Algebra.TensorProduct.piRightOfFinitePresentation`, `Algebra.TensorProduct.piRightOfFinitePresentation_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
