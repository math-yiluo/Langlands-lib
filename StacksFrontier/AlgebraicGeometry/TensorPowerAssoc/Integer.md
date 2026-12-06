# The integer addition law in nonnegative degrees

Module `StacksFrontier.AlgebraicGeometry.TensorPowerAssoc.Integer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object L in a monoidal category with two-sided tensor inverse data h, `Stacks.TensorPowers.TensorInverse.addNatIso_natCast` and `addIso_natCast` identify the integer power addition isomorphism at two natural exponents with `Stacks.GradedSections.powAddIso`. The tensor-power objects agree definitionally there; induction on the second exponent removes the identity maps inserted by the integer recursion.

`addIso_one_right_natCast` specializes to multiplication by degree one: it is the left unit isomorphism identifying the first power with L, tensored on the left by the first factor. The comparison does not handle negative exponents. The module docstring also announces the associativity, unit and commutativity constraints for the integer addition law in nonnegative degree, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowerAssoc/Integer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.TensorPowers.TensorInverse.addIso_assoc_natCast`, `Stacks.TensorPowers.TensorInverse.addIso_comm_natCast`, `Stacks.TensorPowers.TensorInverse.addIso_zero_left_natCast`, `Stacks.TensorPowers.TensorInverse.addIso_zero_right_natCast`, `Stacks.TensorPowers.TensorInverse.succIso_natCast`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
