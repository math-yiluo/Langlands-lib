# Étaleness on affine opens and at points

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S`, `AlgebraicGeometry.EtaleAt` at x means that some affine opens `U ∋ x`, `V ⊆ S`, with `U ⊆ f⁻¹V`, give an étale homomorphism `𝒪_S(V) → 𝒪_X(U)`. `AlgebraicGeometry.etale_iff_forall_etaleAt` identifies étaleness of f with this condition at every point by the affine-local criterion for the ring-map property.

For any such pair of affine opens with an étale map of sections, `AlgebraicGeometry.etale_resLE_of_appLE_etale` proves that the induced morphism `f.resLE V U e : U ⟶ V` of open subschemes is étale. It identifies the map with the coordinate-ring homomorphism of the two affine schemes. The module docstring also announces a companion result starting from étaleness at a point; the file does not hold it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02GI](https://stacks.math.columbia.edu/tag/02GI) | `EtaleAt` | etale_at_point |
| [02GI](https://stacks.math.columbia.edu/tag/02GI) | `AlgebraicGeometry.Etale` | etale_morphism |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 IX 1.1 | `EtaleAt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Etale/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isAffineOpen_etale_comp_ι_of_etaleAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
