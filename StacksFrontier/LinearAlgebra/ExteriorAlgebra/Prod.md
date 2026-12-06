# Exterior algebras and powers of finite free direct sums

Module `StacksFrontier.LinearAlgebra.ExteriorAlgebra.Prod`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For finite free coordinate modules V and W over a commutative ring R, the exterior algebra of V × W is the graded tensor product of their exterior algebras. Taking its homogeneous components gives the corresponding direct-sum formula for exterior powers.

`gradedTensorAppend` is the graded tensor product with Koszul signs. `exteriorAppend_algEquiv` identifies the exterior algebra of V × W with it. On generators the forward map sends (v, w) to ι(v) ⊗ 1 + 1 ⊗ ι(w), where ι denotes the inclusion into the respective exterior algebra. The inverse multiplies the images of the two factors under their exterior algebra inclusions, in that order.

`extPow_prod_equiv_directSum` identifies the nth exterior power of V × W with the direct sum, over p + q = n, of the pth exterior power of V tensored with the qth exterior power of W. `exteriorPower_append_equiv_directSum` transports the equivalence to the coordinate module of rank r + s using `finAppendProdEquiv`. Computation lemmas identify the inverse image of a pure tensor in a summand with the product of the two embedded exterior elements.

For an arbitrary R-module and linear form φ, `contractLeft_graded_leibniz` gives the Leibniz rule for contraction, with sign (−1)ᵖ on the second term when the first factor has degree p. `map_contractLeft_pow` shows that contraction by a pulled-back form on a homogeneous element commutes with the induced exterior algebra map. `contractLeft_extPow_zero` gives vanishing in degree zero.

The algebra maps come from the universal properties using square-zero generators and graded commutation. To restrict to degree n, the proof shows that the forward image is supported on p + q = n and that the inverse sends generators of those components to homogeneous products. The contraction identities follow by induction on exterior degree.

The direct-sum equivalences are stated for `Fin r → R` and `Fin s → R`. The contraction lemmas allow arbitrary modules over R.

`exteriorPowerCongr` is the linear equivalence of exterior powers induced by a linear equivalence. Places in EGA and SGA are in the table below.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 V 2.2.1 | `exteriorAppend_algEquiv` | special case |
| EGA | 0 4.1.5 | `exteriorPowerCongr` | special case |
| SGA | 5 III 6.9 | `extPow_prod_equiv_directSum` | 6.9.0 |
| SGA | 6 V 2.2.1 | `extPow_prod_equiv_directSum` | special case |
| SGA | 5 III 6.9 | `exteriorPower_append_equiv_directSum` | 6.9.0 |
| SGA | 6 V 2.2.1 | `exteriorPower_append_equiv_directSum` | special case |
| EGA | III 1.1.1 | `contractLeft_graded_leibniz` | i_f is an antiderivation |
| EGA | III 1.1.5 | `map_contractLeft_pow` | Formula (1.1.5.2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/LinearAlgebra/ExteriorAlgebra/Prod.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
