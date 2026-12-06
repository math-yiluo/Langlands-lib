# Irreducible components on finite open covers

Module `StacksFrontier.AlgebraicGeometry.Limits.SigmaIrreducibleComponents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`subsingleton_irreducibleComponents_of_isPreirreducible` shows that a preirreducible space has at most one irreducible component, since any component must then be the whole space. An open subspace of an irreducible space is preirreducible, giving `finite_irreducibleComponents_isOpen_of_irreducibleSpace`. More generally, `finite_irreducibleComponents_of_isPreirreducible_cover` proves finiteness for a finite cover by preirreducible opens: at most one component meets each such open. `finite_irreducibleComponents_of_isCompact_sigma` applies this to a quasi-compact open of a coproduct of irreducible schemes, since the intersections with summands form a preirreducible open cover and admit a finite subcover; the family of summands may be infinite.

Stacks Project, Tags 004V, 004W and 0357.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/SigmaIrreducibleComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
