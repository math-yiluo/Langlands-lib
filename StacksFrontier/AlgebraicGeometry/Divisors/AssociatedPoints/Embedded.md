# A point specializing to the generic point of a component

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Embedded`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a T₀ space, if `x` is a generic point of an irreducible component `Z` and `y ⤳ x`, then `Topology.eq_of_specializes_isGenericPoint` gives `y = x`. The closure of `{y}` is irreducible and contains the closure of `{x}`, namely `Z`. Maximality of the component makes the closures equal, and T₀ makes their generic points equal. The definitions of embedded points and components announced in the docstring are not stated here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Embedded.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.HasNoEmbeddedAssociatedPoints`, `AlgebraicGeometry.HasNoEmbeddedPoints`, `AlgebraicGeometry.IsEmbeddedAssociatedPoint`, `AlgebraicGeometry.IsEmbeddedComponent`, `AlgebraicGeometry.IsEmbeddedPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
