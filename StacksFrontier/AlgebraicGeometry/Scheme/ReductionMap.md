# Morphisms between reductions

Module `StacksFrontier.AlgebraicGeometry.Scheme.ReductionMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism from a reduced scheme kills the nilradical of its target. Thus a scheme morphism f induces `reductionMap f`: precompose with the reduction of its source, then factor through the reduction of its target. The defining equation is compatibility with the inclusions of the reductions. Since these inclusions are monomorphisms, the induced maps respect composition and preserve sections. Applying the construction to an isomorphism and its inverse gives `reductionIso` between the reductions, again compatible with the inclusions.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 5.1.5 | `reductionMap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/ReductionMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isClosedImmersion_reductionMap`, `AlgebraicGeometry.reductionIso_hom`, `AlgebraicGeometry.reductionIso_inv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
