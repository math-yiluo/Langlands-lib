# Generation of stalks by sections on an affine open

Module `StacksFrontier.AlgebraicGeometry.Modules.AffineGermSpan`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module F on a scheme X, sections over an affine open V generate the stalks at points of V. A module of finite type admits one finite family of sections that works at every such point.

`Stacks.AffineGermSpan.span_range_germ_sections_eq_top` says that for each x in V the germs of all sections over V span Fₓ over the structure-sheaf stalk. `exists_finite_sections_span_germ` adds the hypothesis that F is of finite type and gives a finite family in Γ(F, V) whose germs span Fₓ for every x in V.

For the first result, represent a germ on a basic open inside V and use localization of sections to express it as the germ of a section over V multiplied by an inverse power of the defining function. For the finite result, choose module generators of Γ(F, V) using its finiteness over Γ(X, V) and transfer generation through the germ map.

The span uses the `RingCat`-valued stalk with the scoped module action from `Stacks.FinGenFromCover`. The proof of generation computes units in the `CommRingCat`-valued stalk and transfers the scalar action. The finite indexing type is lifted to the scheme's universe.

References include Tag 01I8 for localization of sections and Tag 01PB for finiteness of sections, as well as Tag 01PW and Tag 01AN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/AffineGermSpan.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
