# Recognizing a dualizing complex on an affine cover

Module `StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexCoverCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme X, `Stacks.Duality.isDualizingComplex_of_hasDualizingModelOn_cover` shows that K ∈ D(𝒪_X) is dualizing if it carries a dualizing model on every member of one affine open cover. The cover first gives quasi-coherence of the cohomology sheaves by `isQuasicoherent_homology_of_hasDualizingModelOn_cover`: locally the cohomology sheaves are associated to finite modules.

For an affine U and f ∈ Γ(U,𝒪_X), `hasDualizingModelOn_basicOpen` restricts a dualizing model to D(f). The ring of sections there is the localization at f, so extension of scalars is exact and preserves the dualizing property. `Stacks.AffineTilde.tildeIsoSpecRestrictDerivedIso` identifies the restriction of an associated complex between nested affine opens with its extension of scalars, under the stated open immersion and exactness hypotheses.

Conversely, `hasDualizingModelOn_of_span_basicOpen` assumes quasi-coherent cohomology and a finite family of sections generating the unit ideal on U, with dualizing models on their basic opens. The affine derived equivalence supplies a presenting complex on U. Full faithfulness identifies each localization with a given dualizing model; the ring-theoretic locality criterion gives dualizingness on U. These two steps permit passage from the cover to all affine opens. The file proves only this direction; the equivalence of Tag 0A86 that the module docstring announces is not in it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexCoverCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 21 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.isDualizingComplex_iff_exists_affineOpenCover`, `Stacks.Duality.isDualizingComplex_of_forall_exists_hasDualizingModelOn`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
