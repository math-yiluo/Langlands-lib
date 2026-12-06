# Relative Proj over a principal open of the base

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Charts.BasicOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Each homogeneous piece of the algebra is quasi-coherent, so restricting from an affine base open W to D(g) localizes every degree at g. In `isAwayDegreewise_basicOpen`, the image of g is a unit, one can clear denominators to lift a homogeneous section, and a homogeneous section restricting to zero is killed by a power of g.

The torsion clause uses `exists_pow_smul_eq_zero`: a section of a quasi-coherent module over an affine open that vanishes on D(g) is killed by a power of g. It follows, when D(g) is also affine, that the transition of Proj charts for D(g) ⊆ W is an open immersion (`isOpenImmersion_projInclusionMap_basicOpen`). Its image is the part of the larger chart over D(g) (`opensRange_projInclusionMap_basicOpen`), which `projInclusionToOpen_preimage` identifies with the standard open of Proj defined by the degree-zero image of g in the section ring over W. These are the two topological statements of Tag 01NO for a standard open inside an affine open.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Charts/BasicOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
