# Generic points under homeomorphisms

Module `StacksFrontier.Topology.Irreducible.GenericPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A homeomorphism identifies the sets of points whose singleton closures are irreducible components (Mathlib's `genericPoints`).

For any homeomorphism e between topological spaces X and Y, `Homeomorph.mem_genericPoints` sends a point of `genericPoints X` to one of `genericPoints Y`. It uses that e carries the closure of {x} to the closure of {e x}, and Mathlib's theorem that a continuous open surjection with preirreducible fibres maps irreducible components onto irreducible components; the fibres of e are subsingletons, hence preirreducible.

`Homeomorph.bijOn_genericPoints` deduces that e restricts to a bijection from `genericPoints X` onto `genericPoints Y`: injectivity is that of e, and surjectivity comes from the first result applied to the inverse homeomorphism. Both spaces are arbitrary topological spaces.

The module docstring also announces an equivalence form of the first result, which the file does not state.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Irreducible/GenericPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Homeomorph.mem_genericPoints_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
