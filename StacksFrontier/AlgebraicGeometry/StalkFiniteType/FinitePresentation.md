# Finite presentation of stalks of a finitely presented sheaf

Module `StacksFrontier.AlgebraicGeometry.StalkFiniteType.FinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.StalkFiniteType.finitePresentation_stalk`: a finitely presented sheaf of modules M on a scheme X has a finitely presented stalk over the local ring 𝒪_{X,x} at each point x. On an affine spectrum the sheaf is quasi-coherent, hence associated to its module of global sections, which is finitely presented (Tag 01PC). Its stalk is a localization of that module and retains finite presentation.

`isFinitePresentation_pullback`: the pullback of a finitely presented sheaf of modules along a morphism of schemes is finitely presented (Tag 01BQ). `finitePresentation_stalk_of_flat`: for a flat morphism g : X → Y, if the stalk of g^*F at x is finitely presented over 𝒪_{X,x}, then the stalk of F at g(x) is finitely presented over 𝒪_{Y,g x}; the stalk map is flat and local, and Tag 0098 identifies the stalk of g^*F with the base change of the stalk of F. The main theorem pulls M back to an affine open neighbourhood and then to the spectrum of its ring of sections, applies the affine computation there, and descends along these two flat morphisms.

The module docstring also lists a descent statement for finite generation of stalks, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkFiniteType/FinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.StalkFiniteType.finite_stalk_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
