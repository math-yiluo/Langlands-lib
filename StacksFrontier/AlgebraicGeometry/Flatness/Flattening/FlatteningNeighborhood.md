# Data and two constructions for a flattening neighborhood

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FlatteningNeighborhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.FlatteningNeighborhood f F U x`, for f : X → S, a quasi-coherent module F on X, an open U ⊆ S and a point x, is a structure holding an étale, quasi-compact `toBase : base → S`, an étale `toSource : source → X` with a point mapping to x, a morphism `map : source → base` with `toSource ≫ f = map ≫ toBase`, and an ideal sheaf `center` on `base`, finitely presented with support disjoint from the preimage of U, such that the strict transform of the pullback of F to `source` along the blowup of `base` in `center` is flat over that blowup. It is one point's worth of the input of Tag 0814.

- `AlgebraicGeometry.nonempty_flatteningNeighborhood_of_notMem_supp`: for F also of finite type and x outside its support, a flattening neighbourhood exists, with source the complement of the support, base S and the unit ideal as centre; the module is already flat over S there, its stalks being zero.
- `AlgebraicGeometry.nonempty_flatteningNeighborhood_of_elementaryDevissage`: for S quasi-separated and an elementary dévissage D of F at a point x of its fibre support, a centre on the base neighbourhood of D, finitely presented and disjoint from the preimage of U, that flattens the strict transform of the direct image of D's module along its finite map to the smooth scheme, gives a flattening neighbourhood. Flatness of a strict transform is unchanged by direct image along an affine morphism (here the finite map and the closed immersion of the dévissage) and by the dévissage's isomorphism of that direct image with the pullback of F.

The construction from a one-step dévissage, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FlatteningNeighborhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 20 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.nonempty_flatteningNeighborhood_of_oneStepDevissage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
