# Quasi-coherence via a five-term exact sequence and affine locality

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageQcoh.LocalityAndExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A → B → M → C → D be a sequence of modules on a scheme X, exact at B, at M and at C. If A, B, C and D are quasi-coherent, so is M (`isQuasicoherent_of_exact₄`). The proof places M in the short exact sequence 0 → coker(A → B) → M → ker(C → D) → 0: exactness at B and at C makes the two maps a monomorphism and an epimorphism, exactness at M is transported along `cokernel.π` and `kernel.ι`, and quasi-coherence is closed under kernels, cokernels and extensions.

`isQuasicoherent_rightDerivedPlus_of_affineOpens`: for f : X ⟶ S, a module F on X and p ∈ ℤ, if for every affine open V of S the p-th higher direct image along f ∣_ V of the restriction of F to f⁻¹(V) is quasi-coherent, then the p-th higher direct image `(Scheme.Modules.pushforward f).rightDerivedPlus p` of F is quasi-coherent. No hypothesis is put on f or on F. In negative degrees the higher direct image is quasi-coherent by vanishing; in degree n ≥ 0 its restriction to V is identified with the higher direct image of the restricted data, and quasi-coherence is local on S.

The base case over an affine base that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageQcoh/LocalityAndExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerivedPlus_restrict_isAffineOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
