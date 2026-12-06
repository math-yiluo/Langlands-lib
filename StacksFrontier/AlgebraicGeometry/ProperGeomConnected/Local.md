# Integral algebras over a field and one-point spectra

Module `StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative K-algebra A integral over a field K, `krullDimLE_zero` says every prime of A is maximal: its contraction is the zero prime of K, which is maximal, and integrality gives maximality upstairs.

`isUnit_of_coeff_zero_ne_zero` proves that an element satisfying a polynomial with nonzero constant term is a unit, since its product with the evaluated quotient by X is a nonzero scalar. When `0, 1` are the only idempotents, `isUnit_or_isNilpotent` applies to each element integral over K, even without integrality of the whole algebra. If the constant term of a monic polynomial annihilating x is nonzero, x is a unit; otherwise factor it as Xᵐ·q with m > 0 and q(0) ≠ 0. Bézout for Xᵐ and q gives two complementary orthogonal idempotents on evaluation at x, forcing either xᵐ = 0 or xᵐ to be a unit.

For nontrivial integral A with this idempotent condition, `isLocalRing_and_krullDimLE_zero` applies the unit-or-nilpotent criterion, and `subsingleton_primeSpectrum` gives a subsingleton spectrum, which is nonempty by nontriviality. The `krullDimLE_zero_of_isIntegral` and `subsingleton_primeSpectrum_of_isIntegral` forms take an integral ring homomorphism out of the field instead.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperGeomConnected/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
