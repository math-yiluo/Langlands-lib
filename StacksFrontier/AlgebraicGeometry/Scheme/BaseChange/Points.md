# Residue fields at points of a fibre product

Module `StacksFrontier.AlgebraicGeometry.Scheme.BaseChange.Points`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A point of X ×_S Y is represented by points x and y over the same point s and a prime of κ(x) ⊗[κ(s)] κ(y). Given that point classification, which is Mathlib's `Scheme.Pullback.carrierEquiv`, `isIso_residueFieldMap_specTensorTo_comp_residueFieldIso` proves the residue-field statement of Tag 01JT: the canonical field map from the residue field of the point of the fibre product to the residue field of the prime in this tensor product is an isomorphism. The lift of the residue-field point factors through the spectrum of the tensor product and splits the induced map, which is injective as a map of fields.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01JT](https://stacks.math.columbia.edu/tag/01JT) | `isIso_residueFieldMap_specTensorTo_comp_residueFieldIso` | residue fields |
| [01JT](https://stacks.math.columbia.edu/tag/01JT) | `AlgebraicGeometry.Scheme.Pullback.carrierEquiv` | points |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 V 7.3 | `AlgebraicGeometry.Scheme.Pullback.carrierEquiv` | partial |
| EGA | I 3.4.9 | `AlgebraicGeometry.Scheme.Pullback.carrierEquiv` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/BaseChange/Points.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
