# Stability of the sectioned locus under generalization

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.GeneralizationStableLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat morphism of finite presentation with geometrically reduced fibres and a section, `ConnectedAlongSection.locusStableUnderGeneralization` (with the alias `AlgebraicGeometry.locusStableUnderGeneralization`) proves the proposition `LocusStableUnderGeneralization`: the union of the connected components selected by the section in the fibres is closed under generalization (the content of the proof of Tag 055Q). The affine-base result, `mem_locus_of_specializes_over_spec`, models the morphism and section over the spectrum of a finitely generated ℤ-subalgebra of the base ring, a Noetherian stage, applies the locally Noetherian specialization argument with the relevant fibre condition, and transports the locus through base change. For a general base, restrict to an affine neighbourhood of the image of the specialized point; it also contains the image of the generalization. This proves the stability input used in the openness argument, not openness alone. The module docstring also lists a version for one sectioned situation, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/GeneralizationStableLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ConnectedAlongSection.mem_locus_of_specializes`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
