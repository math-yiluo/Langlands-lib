# Adic topologies on quotient rings

Module `StacksFrontier.Topology.Algebra.AdicTopology.QuotientAdic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If the powers of an ideal I define the topology of a commutative topological ring R, their images define the quotient topology on R ⧸ J for any ideal J.

The theorem `isAdic_map_quotient_mk` expresses this using Mathlib’s `IsAdic` predicate. Powers of the image ideal are open because the quotient map is open and carries each power of I onto the corresponding power of its image. Any neighbourhood of zero downstairs pulls back to a neighbourhood containing some power of I, so the image powers form a neighbourhood basis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Algebra/AdicTopology/QuotientAdic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
