# Strictly perfect complexes are K-flat

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space, with one universe. A strictly perfect complex of 𝒪_X-modules (`IsStrictlyPerfect`, Tag 08C4) has only finitely many nonzero terms, each a direct summand of a finite free module.

- `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.presheafIsFlat_of_isDirectSummandOfFiniteFree`: a direct summand M of 𝒪_X^{⊕n} is flat as a presheaf of modules: each M(U) is a retract of 𝒪_X(U)ⁿ, hence a flat 𝒪_X(U)-module, and a presheaf of modules with flat sections is flat (Tag 03ES).
- `isFlat_of_isDirectSummandOfFiniteFree`: such an M is flat as a sheaf of modules, because sheafification along the identity of rings preserves flatness and its counit identifies the result with M.
- `kFlat_of_isStrictlyPerfect`: a strictly perfect complex is K-flat (`KFlat`), since it is bounded above with flat terms (Tag 06YQ, as `kFlat_of_boundedAbove_of_flat`).

The docstring also cites Tags 08C5 and 03ET.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/StrictlyPerfectIsKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
