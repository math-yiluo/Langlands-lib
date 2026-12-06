# From geometric irreducibility spreading to connectedness and the section locus

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ConnectedAfterShrinking`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The stated geometric-irreducibility spreading property (`GeometricallyIrreducibleAfterShrinking`, the conclusion of Tag 0559) implies the analogous geometric-connectedness spreading property (`GeometricallyConnectedAfterShrinking`, the conclusion of Tag 055G): `AlgebraicGeometry.geometricallyConnectedAfterShrinking_of_geometricallyIrreducible`. Combining it with the results granted Tag 055G gives, for a morphism with a section that is locally of finite presentation, quasi-compact and quasi-separated, local constructibility of the union of the fibre components containing the section (`ConnectedAlongSection.isLocallyConstructible_locus_of_geometricallyIrreducible`, Tag 055P). If that union is also stable under generalization, it is open (`ConnectedAlongSection.isOpen_locus_of_geometricallyIrreducible`, Tag 055R). Both the spreading property and, for openness, stability under generalization are explicit inputs. The module docstring also announces restatements of Tags 055N and 055Q, which the file does not hold.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ConnectedAfterShrinking.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ConnectedAlongSection.clopenLocusAfterShrinking_of_geometricallyIrreducible`, `AlgebraicGeometry.ConnectedAlongSection.locus_mem_nhdsSet_fiberComponent_of_geometricallyIrreducible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
