# Projective amplitude and endpoint Ext vanishing

Module `StacksFrontier.Algebra.Homology.ProjectiveDimension.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring `R`, work in the derived category of `R`-modules with the chosen `HasDerivedCategory` instance. The file proves the forward implication of [Stacks Project, Tag 0A5P](https://stacks.math.columbia.edu/tag/0A5P): `ext_vanishes_of_hasProjectiveAmplitude` says that if `K` has projective amplitude in `[a, b]` (the library's `HasProjectiveAmplitude`), then `Extⁱ(K, N)` vanishes for every module `N` placed in degree zero and every `i` outside `[-b, -a]`. Vanishing is expressed by being a subsingleton. For `i < -b` the proof uses bounds in the derived category; for `i > -a` it uses `subsingleton_hom_of_projective_strictly_disjoint`: a bounded complex of projectives is K-projective, and chain maps between complexes with disjoint supports vanish (`hom_eq_zero_of_strictly_disjoint`).

The converse, announced in the module docstring as a characterization by Ext and cohomology vanishing, is not in the file. The file does prove its endpoint step: under `Small.{v} R`, let `P` be a complex of projectives vanishing above `b`, with image isomorphic to `K`. If `Ext^(1-a)(K, N)` vanishes for every module `N` in the universe of the modules, then `P.opcycles a` is projective (`opcycles_projective_of_ext_subsingleton`, from the form `opcycles_projective_of_ext_endpoint` with maps to `N` placed in degree `a - 1`). In the proof, the obstruction to factoring a tentative lift through the opcycles gives a map to the kernel of the given epimorphism placed in degree `a - 1`. K-projectivity turns the vanishing of this map in the derived category into a null-homotopy, and subtracting the resulting correction makes the lift descend to the opcycles.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/ProjectiveDimension/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 7 are kept. The 9 left out are not needed by the results for which the extract is made: `StacksDraft.ProjectiveDimension.endpointVanishing_of_upperVanishing`, `StacksDraft.ProjectiveDimension.exists_projective_representative_boundedAbove`, `StacksDraft.ProjectiveDimension.extOutsideVanishes_of_upperVanishing`, `StacksDraft.ProjectiveDimension.hasProjectiveAmplitude_iff_ext_vanishing`, `StacksDraft.ProjectiveDimension.hasProjectiveAmplitude_of_endpointVanishing`, `StacksDraft.ProjectiveDimension.homologyVanishing_of_endpointVanishing`, `StacksDraft.ProjectiveDimension.isZero_homology_of_ext_subsingleton`, `StacksDraft.ProjectiveDimension.isZero_homology_of_subsingleton_hom_single`, `StacksDraft.ProjectiveDimension.upperVanishing_of_extOutsideVanishes`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
