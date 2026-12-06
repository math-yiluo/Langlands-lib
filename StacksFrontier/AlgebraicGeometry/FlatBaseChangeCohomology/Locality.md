# Locality of invertibility of the base-change map

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative square over g : S′ → S and M an 𝒪_X-module, `Stacks.AlgebraicGeometry.FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_isOpenCover` proves invertibility of g* f_*M → f′_* (g′)*M if the corresponding maps for the rectangles obtained by shrinking S′ to the members of an open cover are invertible. For an open V, `isIso_pullback_map_baseChangeNatTrans` uses pasting and the open-restriction direct-image isomorphism to deduce invertibility after pullback along V ↪ S′. Restriction agrees with this pullback and detects isomorphisms on a cover. This is an underived locality criterion, with no flatness or quasi-coherence hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
