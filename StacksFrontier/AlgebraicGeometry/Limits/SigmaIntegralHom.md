# Coproducts of integral morphisms

Module `StacksFrontier.AlgebraicGeometry.Limits.SigmaIntegralHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integral morphisms `q i : Y i → S`, with index type in the universe of the schemes, assume that for each affine open `W ⊆ S` only finitely many preimages `q i ⁻¹ W` are nonempty. `isIntegralHom_sigmaDesc` proves that the induced map `∐ Y → S` is integral. Over `W`, its preimage is a finite disjoint union of the nonempty affine inverse images and hence affine. A section there satisfies a monic polynomial on each such summand by integrality of `q i`; the product of the finitely many polynomials kills the section on the whole preimage by sheaf locality. The finiteness assumption is on the summands meeting each affine target open, not on the whole index set. The special case of a finite family, which the module docstring lists, is not in this file.

Integral morphisms: Stacks Project, Tag 01WM.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/SigmaIntegralHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIntegralHom_sigmaDesc_of_finite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
