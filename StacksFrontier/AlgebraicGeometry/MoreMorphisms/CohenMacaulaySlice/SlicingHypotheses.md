# Two input statements for relative regular slicing

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.SlicingHypotheses`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines two propositions used as inputs elsewhere. The first, `Stacks.AlgebraicGeometry.Statement063I` (from Tag 063I), says that global functions forming a regular sequence at a stalk on a locally Noetherian scheme cut out a quasi-regular immersion after restriction to a neighborhood. The second, `Stacks.AlgebraicGeometry.Statement063W` (from Tag 063W), starts with a flat locally finitely presented ambient scheme over a base and a locally finitely presented closed subscheme flat over the base at the chosen point. If the fibre immersion there is quasi-regular on a neighborhood, then the subscheme is both a relative quasi-regular immersion and a regular immersion after shrinking. This file defines these inputs, without proving them. The module docstring calls them not yet available in the library; they are proved elsewhere, as `Stacks.AlgebraicGeometry.statement063I` and `Stacks.AlgebraicGeometry.statement063W`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/SlicingHypotheses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
