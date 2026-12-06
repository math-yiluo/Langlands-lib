# Inverse images of reduced closed-point centres

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ModifyingLocalRings.PointBlowupSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism q to W, a map from the residue-field spectrum at a closed point w of W that lifts the residue-field point gives a factorization of the inclusion of the reduced subscheme at w through q.

If q is injective on points, the fibre over the reduced point maps isomorphically to it and z lies above w, then `vanishingIdeal_singleton_comap` identifies the inverse image ideal with the vanishing ideal of the reduced closed point z. The hypotheses ensure both set-theoretic uniqueness and the reduced scheme structure. Specializations cover an isomorphism and the projection obtained by pulling back a monomorphic preimmersion when the residue-field point lifts. The file also identifies the blowups of an ideal and its inverse image along an isomorphism, compatibly with projection to the base.

For x over s, `pointToSpecStalk` gives the map from the spectrum of the residue field of x to the spectrum of the base local ring at s. Composing with the local scheme's map to the base recovers the original residue-field point over the base.

The module docstring announces factorizations as sequences of point blowups, blowing up in an ideal with empty support, and the localization of such a sequence at the distinguished points (Tag 0BFY); none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ModifyingLocalRings/PointBlowupSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 8 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
