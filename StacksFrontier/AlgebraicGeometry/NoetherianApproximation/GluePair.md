# Gluing two schemes along an open subscheme

Module `StacksFrontier.AlgebraicGeometry.NoetherianApproximation.GluePair`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given open immersions `W ⟶ X` and `W ⟶ Y`, the file constructs the scheme obtained by identifying the two copies of `W` and proves its universal property.

`AlgebraicGeometry.Scheme.gluePair` is the colimit of `Scheme.gluePairDiagram`, the span with common source `W`. The canonical maps `gluePairInl` and `gluePairInr` are open immersions, agree on `W` by `gluePair_condition`, and cover the glued scheme by `gluePair_opensRange_sup`. For maps out of `X` and `Y` to a common target which agree on `W`, `gluePairDesc` gives their common extension. The restriction lemmas compute its composites with the two inclusions, and `gluePair_hom_ext` gives uniqueness.

`compactSpace_gluePair` gives quasi-compactness when both sides are quasi-compact. `locallyOfFiniteType_terminal_from_gluePair` gives local finite type over the terminal scheme when both sides have that property. Together these amount to finite type over the terminal scheme, though the file states the two parts separately.

The diagram consists of open immersions and is locally directed. Its colimit legs are jointly surjective, with the leg for `W` factoring through either side. The cover by the two images proves quasi-compactness by a finite union of compact sets and local finite type by Zariski locality on the source.

Reference is Tag 01JA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NoetherianApproximation/GluePair.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
