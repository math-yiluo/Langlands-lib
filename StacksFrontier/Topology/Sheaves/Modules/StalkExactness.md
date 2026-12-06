# Exactness of the stalk functor on sheaves of modules

Module `StacksFrontier.Topology.Sheaves.Modules.StalkExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of rings on a topological space X, everything in one universe u, and x ∈ X. The file concerns exactness of the stalk functor at x, from sheaves of O-modules to Oₓ-modules.

`instPreservesFiniteLimitsPresheafStalkFunctor` says that the stalk functor on presheaves of abelian groups preserves finite limits: it is a colimit over the filtered category of open neighbourhoods of x, and filtered colimits of abelian groups commute with finite limits. `instPreservesFiniteColimitsStalkFunctor` says that the stalk functor on sheaves of modules preserves finite colimits; it is found by instance search, an imported file having shown that this functor preserves all colimits (Tag 01AH). Left exactness on sheaves of modules is imported, not proved here. `isZero_stalkFunctor_obj_iff` says that the stalk of a sheaf of O-modules M is zero as an Oₓ-module if and only if the stalk at x of its underlying presheaf of abelian groups is zero; the two have the same carrier.

The module docstring also announces that cohomological support is a two-out-of-three property for distinguished triangles (Tag 08DA), which this file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/StalkExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.cohomologySupportedOn_obj₂_of_distinguished`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
