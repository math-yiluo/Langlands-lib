# Transport of pseudo-coherence between derived-category realizations

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.InstanceIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two realizations of the derived category of an abelian category, possibly in different universes, `transferQObjIso` transports an isomorphism between the images of two complexes under one localization to an isomorphism under the other. It uses the equivalence of the two localizations at quasi-isomorphisms and the comparison natural isomorphism on images of complexes.

For a ringed space and a fixed complex K, `isPseudoCoherentFrom_Q_transfer` transfers m-pseudo-coherence of the localization of K between the two realizations. A complex witnessing the property and its local approximation data stay the same; only the isomorphism of its localization with that of K is transported.

The module docstring also announces the same transfer for pseudo-coherence without a bound; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/InstanceIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isPseudoCoherent_Q_transfer`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
