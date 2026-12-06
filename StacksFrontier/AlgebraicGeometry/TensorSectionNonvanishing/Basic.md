# Nonvanishing of products of sections

Module `StacksFrontier.AlgebraicGeometry.TensorSectionNonvanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two modules on a scheme, a product of global sections can be formed using their maps out of the monoidal unit. The product is nonvanishing only where both factors are, and for invertible modules its nonvanishing open is exactly the intersection.

## Multiplication by sections

`mulRight F f` is the module map from `F` to `F ⊗ G` given by the right unitor and tensoring with the global section `f` of `G`. `mulLeft e G` is the corresponding map from `G`. `mulSec F f` evaluates right multiplication on a section over any open and commutes with restriction. `unitMul e f` is the composite of `e` with right multiplication. `unitMul_eq_mulLeft` identifies it with the composite of `f` with left multiplication by `e`.

## Stalks and nonvanishing

- `surjStalk_mulRight` gives surjectivity on the stalk at any point where `f` is nonvanishing, for invertible `G` and arbitrary `F`. `generates_mulSec` transports a generating germ of a section over an open through a surjective stalk map of this form.
- `nonvanishingLocus_unitMul_subset_left` and `nonvanishingLocus_unitMul_subset_right` give the two inclusions for arbitrary modules. `nonvanishingLocus_unitMul` and `nonvanishingOpen_unitMul` give equality with the intersection for two invertible modules.

For the inclusions, the two expressions for the product make the germ the image of a factor's germ under a linear stalk map, which preserves the maximal-ideal submodule. In the reverse direction, the first germ generates at a point of its nonvanishing locus, and multiplying by the nonvanishing second section gives a surjection on stalks, so the product germ generates the invertible stalk.

The equality treats the product remark of Tag 01CY for two invertible factors. It uses `unitMul` with the library's sheaf tensor. Applying it to elementary-tensor sections would require a comparison with `SectionTensorFormula.tensorSection`. The stalk theorem supplies surjectivity, and `mulSec` takes its multiplier globally.

References include Tag 01CY, Tag 01CU, EGA 0 5.5.3 and EGA II 4.6.13.1 (ii).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.5.3 | `nonvanishingLocus_unitMul_subset_left` | partial |
| EGA | 0 5.5.3 | `nonvanishingLocus_unitMul_subset_right` | partial |
| EGA | 0 5.5.3 | `nonvanishingLocus_unitMul` | special case |
| EGA | II 4.6.13.1 | `nonvanishingLocus_unitMul` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorSectionNonvanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
