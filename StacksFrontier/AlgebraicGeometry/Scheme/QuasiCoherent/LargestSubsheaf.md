# The largest quasi-coherent subsheaf of a subobject

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LargestSubsheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A submodule of a quasi-coherent module sheaf contains a largest quasi-coherent submodule, characterized by a unique factorization property.

`existsUnique_quasicoherentSubobject` assumes that `F` is quasi-coherent and allows any `G : Subobject F`. It gives a unique quasi-coherent subobject of `G` through which every map from a quasi-coherent module to `G` factors uniquely. The property is stated as bijectivity of composition with the subobject arrow.

The construction takes the supremum of all quasi-coherent subobjects of `G`. It realizes the supremum as the image of the map from their coproduct, using closure under coproducts and the theorem on images of maps between quasi-coherent modules after composing into `F`. The same image argument supplies the factorization of each map to `G`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01QZ](https://stacks.math.columbia.edu/tag/01QZ) | `existsUnique_quasicoherentSubobject` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/LargestSubsheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
