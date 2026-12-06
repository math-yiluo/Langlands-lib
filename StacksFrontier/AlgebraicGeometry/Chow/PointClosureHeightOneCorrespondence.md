# Local spectrum, specialization and height

Module `StacksFrontier.AlgebraicGeometry.Chow.PointClosureHeightOneCorrespondence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a point x of a scheme W, `exists_fromSpecStalk_eq` says that each generization of x is the image of a point of `Spec 𝒪_{W,x}` under the canonical morphism `W.fromSpecStalk x`. `fromSpecStalk_le_iff` identifies the specialization order on the images with the order of primes of the local ring, the morphism being an embedding.

`coheight_fromSpecStalk_eq_height` identifies the coheight of an image point in the specialization order of W with the height of the corresponding prime. Chains are compared through the order embedding: every point above an image point is still a generization of x, so it lifts back into the local spectrum, and the height of a prime is its coheight in the spectrum.

The module docstring announces, for an integral W, the correspondence between height-one primes of a two-dimensional local ring and intermediate points of a specialization, with a vanishing sum of tame-symbol orders; none of that is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.4.2 | `fromSpecStalk_le_iff` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/PointClosureHeightOneCorrespondence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 3 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
