# Integer powers in a monoidal category

Module `StacksFrontier.AlgebraicGeometry.TensorPowers.Monoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file constructs the integer tensor powers of an object of a monoidal category with a chosen two-sided tensor inverse. It supplies the isomorphisms for adding degrees and gives the opposite power as a tensor inverse.

## Construction

`TensorInverse L` records an inverse object `L'` and isomorphisms `L ⊗ L' ≅ 𝟙` and `L' ⊗ L ≅ 𝟙`. `natTensorPow` starts at the unit and tensors with `L` on the right at each step. `intTensorPow` uses this recursion on `L` in nonnegative degree and on `L'` in negative degree. `zeroIso` and `oneIso` identify the zero and first powers with the unit and `L`.

`TensorInverse.succIso` and `TensorInverse.predIso` express shifting the degree up or down as tensoring by `L` or `L'`. `TensorInverse.addIso` gives the addition isomorphism for any two integer exponents. `TensorInverse.tensorInversePow` identifies the inverse of power `n` as power `-n`.

## Tensoring as an equivalence

`TensorInverse.isEquivalence_tensorLeft` makes left tensoring by `L` an equivalence with inverse given by left tensoring by `L'`. In a braided category, `tensorInverseOfTensorLeft` constructs the converse and `TensorInverse.tensor` gives an inverse for the tensor product of invertible objects.

The addition isomorphism splits on the sign of the second exponent and iterates the appropriate shift (`addNatIso`, `subNatIso`, by recursion on a natural number), using the inverse isomorphisms to cancel opposite factors. The converse for left tensoring applies the inverse equivalence to the unit and uses the braiding for the second inverse law.

The inverse is chosen data with two independently supplied isomorphisms. This file constructs the addition maps underlying Tag 01CU; their associativity and commutativity are not proved here. The module docstring names lemmas computing `intTensorPow` in nonnegative and negative degree that are not in the file.

References include Tag 01CT, Tag 01CU and EGA 0 5.4.4.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.4 | `addNatIso` | partial |
| EGA | 0 5.4.4 | `subNatIso` | partial |
| EGA | 0 5.4.4 | `addIso` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowers/Monoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 20 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.TensorPowers.intTensorPow_natCast`, `Stacks.TensorPowers.intTensorPow_neg_natCast_succ`, `Stacks.TensorPowers.intTensorPow_zero`, `Stacks.TensorPowers.natTensorPow_succ`, `Stacks.TensorPowers.natTensorPow_zero`, `Stacks.TensorPowers.negOneIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
