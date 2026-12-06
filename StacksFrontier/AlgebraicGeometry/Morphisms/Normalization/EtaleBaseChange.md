# Normalization under étale base change

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Normalization commutes with base change along an étale morphism φ : X ⟶ Y when every quasi-compact open of Y has finitely many irreducible components. The same finiteness condition on X follows from the result for smooth morphisms.

`mem_genericPoints_of_etale` shows that a point lying over the generic point of an irreducible component of Y is itself the generic point of a component of X. `isPullback_normalizationSchemeMap_of_etale` proves that the square of the two normalization maps and the induced morphism of normalizations over φ is cartesian.

The generic-point lemma uses local quasi-finiteness of étale morphisms and the quasi-finiteness criterion over a generic point. The pullback of the normalization of Y is étale over that normal scheme, so it is normal. Its projections carry generic points to generic points, using flatness on the projection to the normalization of Y and the generic-point lemma for φ. The universal property of normalization then provides the inverse to the map from the normalization of X into the pullback.

The cartesian square is the étale case of smooth base change in Stacks Project Tag 07TD. The other references are Tag 035N, Tag 035Q, Tag 034F and Tag 0BAH.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/EtaleBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
