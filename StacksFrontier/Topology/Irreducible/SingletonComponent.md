# A one-point irreducible component is open

Module `StacksFrontier.Topology.Irreducible.SingletonComponent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Topology.Irreducible.isOpen_singleton_of_mem_irreducibleComponents` proves that if a topological space X has finitely many irreducible components and {x} is one of them, then {x} is open. Finiteness is the hypothesis `(irreducibleComponents X).Finite`, not Noetherianity.

The proof enumerates the components by themselves (`componentsOfEquiv` of the identity equivalence) and uses `eq_of_isGenericPoint_mem`: x is the generic point of the closed component {x}, so no other component contains x. Hence x lies in the disjointness locus of the components, and its piece `componentPart` is {x} itself, which is open by `isOpen_componentPart_componentsOfEquiv`. These notions are those of `StacksFrontier.Topology.Irreducible.DisjointComponentLocus`. The module docstring credits the step that places x in the locus to a lemma that the library does not hold; the proof argues it directly.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Irreducible/SingletonComponent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
