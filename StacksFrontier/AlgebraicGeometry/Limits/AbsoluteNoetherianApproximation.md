# Absolute Noetherian approximation from an affine-open step

Module `StacksFrontier.AlgebraicGeometry.Limits.AbsoluteNoetherianApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated scheme S, `Scheme.FiniteTypeApproximation.exists_limitNoetherianSituation_of_isOneAffineOpenStep` gives a `LimitNoetherianSituation` over a nonempty directed preorder whose limit scheme is S itself: a directed system of Noetherian schemes with affine transition maps. It also asserts that every stage is locally of finite type over the terminal scheme, which being Noetherian does not imply. The proof applies the relative approximation result to the system constant at the empty open subscheme, transports the resulting system from the order dual to the opposite of its index preorder, and obtains Noetherianity of the stages from finite type over the integers. The extension of a system by one affine open is assumed as the hypothesis `IsOneAffineOpenStep`; the theorem is not an unconditional proof of absolute Noetherian approximation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/AbsoluteNoetherianApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
