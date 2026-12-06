# A local criterion for effective Cartier divisors

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A closed subscheme of a scheme `X`, given by `I : X.IdealSheafData`, is an effective Cartier divisor when its ideal sheaf is invertible; the file names that ideal sheaf `idealSheafOfModules I`, the kernel ideal sheaf `Stacks.ClosedImmersion.idealSheaf` of the closed immersion. The file reduces this to local data: a rank-one dual basis of the ideal sheaf on each open of a cover, that is a generating section `e` and a dual coordinate `λ` with `λ(e) = 1`.

- `isEffectiveCartierDivisor_of_dualBasisOne`: given opens `V i` (indexed by a type in the universe of `X`) covering `X` and a rank-one dual basis (`Stacks.SheafOfModules.DualBasisOne`) of the ideal sheaf over each, `IsEffectiveCartierDivisor I` holds.
- `isEffectiveCartierDivisor_of_forall_exists_dualBasisOne`: the same, with an open neighbourhood and a dual basis chosen around each point.

Both follow from the library's `Stacks.SheafOfModules.isInvertible_of_dualBasisOne` and the conversion `IsInvertible.toAlgebraicGeometry` to the invertibility notion that defines effective Cartier divisors.

The dual basis for a nonzerodivisor generator is `Stacks.Divisors.dualBasisOneOfPrincipal` in `IdealSheafSections.lean`; with these lemmas it gives the direction of Tag 01WS from such generators to effective Cartier divisors.

## References

Tag 01WS, Tag 0B8M.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
