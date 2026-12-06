# K-flat complexes on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.OnARingedSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space, with one universe u. In the namespace `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback`, `Modules X` is the category of O_X-modules, and three instances pin the universes of `sheafTensor` to u and record that it is additive in each variable and that total tensor complexes exist.

`KFlat X K` says that Tot(G ⊗_{O_X} K) is acyclic for every acyclic complex G; it is the bifunctor form `CochainComplex.KFlatBifunctor.KFlat` of `sheafTensor`, which agrees with `Stacks.SheafOfModules.IsKFlat` by definition. The first two results specialize ringed-site statements:

- `exists_kFlatResolution`: every complex G of O_X-modules receives a quasi-isomorphism K → G, surjective in each degree, from a K-flat complex K with flat terms;
- `kFlat_of_boundedAbove_of_flat`: a complex that is bounded above (zero above some degree) with flat terms is K-flat;
- `kFlat_mappingCone`: the mapping cone of a morphism of K-flat complexes is K-flat, by the two-out-of-three property of K-flatness for a bifunctor, applied to the distinguished mapping-cone triangle.

The docstring cites Tags 06Y9, 06YQ and 06YS.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/OnARingedSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.modules_eq_OXMod`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
