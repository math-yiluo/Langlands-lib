# Dimension of image closures over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.ImageDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X → Y` over a field k, `trdeg_residueField_map_le` bounds `trdeg_k κ(f(x))` by `trdeg_k κ(x)`, using the induced embedding of residue fields as k-algebras. If both structural morphisms are locally of finite type, `topologicalKrullDim_closure_singleton_image_le` bounds the dimension of `closure({f(x)})` by that of `closure({x})` via the residue-field dimension formula.

If X is also a Noetherian space and `A ⊆ X` is closed, `topologicalKrullDim_closure_image_le` gives `dim closure(f(A)) ≤ dim A`; `topologicalKrullDim_closure_range_le` takes `A = X`. Decompose A into finitely many irreducible closed subsets. The closures of the images of their generic points cover the image closure, and the pointwise bound controls the dimension of each piece. No properness of f is required.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.4.2 | `topologicalKrullDim_closure_image_le` | partial |
| EGA | IV 5.4.2 | `topologicalKrullDim_closure_range_le` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/ImageDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
