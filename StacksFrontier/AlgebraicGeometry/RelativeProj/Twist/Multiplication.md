# Multiplicativity of the local fiber comparison

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Multiplication`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded ring map `φ : 𝒜 →+*ᵍ ℬ` with `ℬ₊ ≤ 𝒜₊.map φ`, inducing `Proj ℬ ⟶ Proj 𝒜`, the fibre comparison `fibreMap φ hφ y` at a point `y` of `Proj ℬ` goes from the fibre of the twisting sheaves of `Proj 𝒜` at the image point of `y` to the fibre at `y`; these fibres are the full localizations of the rings themselves, with their ring multiplication. `fibreMap_mul` proves that `fibreMap φ hφ y (z * w) = fibreMap φ hφ y z * fibreMap φ hφ y w`; the proof is `map_mul` for the ring homomorphism `Localization.localRingHom` that the fibre comparison is.

The module docstring announces a product of twisted sections and the compatibility of the comparison on sections with it; neither is in the file, which holds only this lemma on fibres.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Multiplication.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.ProjTwistComparison.sectionsMap_twistSectionsMul`, `Stacks.ProjTwistMultiplication.isModuleFraction_mul`, `Stacks.ProjTwistMultiplication.mul_mem_integerGrading`, `Stacks.ProjTwistMultiplication.mul_mem_moduleSections`, `Stacks.ProjTwistMultiplication.twistSectionsMul`, `Stacks.ProjTwistMultiplication.twistSectionsMul_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
