# Quasi-coherent cohomology of derived pushforward in arbitrary models

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.QcqsPushforwardAnyModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be quasi-compact and quasi-separated with Y quasi-compact. For a complex K with quasi-coherent cohomology and a quasi-isomorphism to a K-injective complex I, `isQuasicoherent_homology_modulePushforward_of_qcqs` proves that the termwise pushforward of I has quasi-coherent cohomology. The complex computes the derived pushforward in the model where the quasi-coherence theorem is available.

`isQuasicoherent_homologyFunctor_derivedPushforward_of_qcqs` gives the assertion in the arbitrary derived-category realization `AnyModel.derivedPushforward`: represent the object by a complex, use a K-injective replacement, identify cohomology with the complex's cohomology via localization, and transport quasi-coherence across the comparison isomorphisms. `isQuasicoherent_homology_derivedPushforward_of_qcqs` specializes to objects already packaged in the quasi-coherent derived subcategory. No bound on the degrees of the object is imposed. The module docstring also announces the case of the inclusion of a quasi-compact open (and of an intersection of two such opens), which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/QcqsPushforwardAnyModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Opens.compactSpace_inf`, `Stacks.Duality.isQuasicoherent_homology_derivedPushforward_opens`, `Stacks.Duality.isQuasicoherent_homology_derivedPushforward_opens_inf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
