# A sheaf of commutative algebras from a graded algebra

Module `StacksFrontier.AlgebraicGeometry.Constructions.GradedAlgebraToAlgebraSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A graded algebra of presheaves of modules with commuting homogeneous products, over an index monoid whose addition commutes, has a commutative direct-sum ring over each object: `mul_comm_total` checks commutativity on pairs of homogeneous elements and extends by additivity. For a graded algebra sheaf, `mul_comm_ungradedSheaf` transports this to the ring sheaf obtained by ungrading and sheafifying.

The constructions in `Stacks.CommRingSheaf` turn a ring with commutative multiplication into a commutative ring, and do so objectwise for presheaves and sheaves, preserving the maps. The sheaf condition for the commutative-ring-valued version follows from the original one because limits are detected on the underlying objects.

`ungradedCommSheaf` gives the resulting commutative ring sheaf, and `ungradedCommStructureMap` gives its map from the original base sheaf of commutative rings. On a scheme, `gradedAlgebraSheaf` packages this map out of the structure sheaf as an algebra sheaf for relative spectrum constructions. Commutativity of the homogeneous products is an explicit hypothesis; no quasi-coherence claim is made here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/GradedAlgebraToAlgebraSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.CommRingSheaf.presheaf_comp_forget₂`, `Stacks.RelativeSpec.ringSheaf_gradedAlgebraSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
