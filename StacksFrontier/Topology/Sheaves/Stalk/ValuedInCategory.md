# Filteredness of the neighbourhood category of a point

Module `StacksFrontier.Topology.Sheaves.Stalk.ValuedInCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one instance. For a point x of a topological space X, `Stacks.Topology.CategoryStalk.openNhds_op_isFiltered` states that the opposite of the category of open neighbourhoods of x is filtered: two neighbourhoods U and V have the common refinement U ∩ V. This is the indexing category of the colimit that defines the stalk at x. The instance is found by `infer_instance` from Mathlib.

The module docstring announces, after Tag 007H, the existence of the stalk as a colimit in the value category C, the comparison of the underlying set of a stalk with the stalk of the underlying presheaf of sets for a faithful functor to types preserving filtered colimits, and the stalk functor; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Stalk/ValuedInCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Topology.CategoryStalk.stalkDiagram`, `Stacks.Topology.CategoryStalk.stalkDiagram_comp_eq`, `Stacks.Topology.CategoryStalk.stalkFunctor`, `Stacks.Topology.CategoryStalk.stalkFunctorObjIso`, `Stacks.Topology.CategoryStalk.stalkUnderlyingSetIso`, `Stacks.Topology.CategoryStalk.stalk_exists`, `Stacks.Topology.CategoryStalk.underlyingPresheafOfSets`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
