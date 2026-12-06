# Projective amplitude of a derived object

Module `StacksFrontier.Algebra.Homology.ProjectiveDimension.Amplitude`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a ring R with a chosen derived category of modules, `HasProjectiveAmplitude K a b` means that K is isomorphic in the derived category to a cochain complex P whose terms are projective R-modules and vanish outside degrees a through b. The bounds are strict on the complex terms, not merely vanishing bounds on cohomology. The existence of P and of a comparison isomorphism is part of the property. This is the library's own notion, separate from Mathlib's projective dimension of a single object, and nothing is proved about it here. The module docstring also announces a definition of finite projective dimension, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A5N](https://stacks.math.columbia.edu/tag/0A5N) | `HasProjectiveAmplitude` | projective amplitude |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/ProjectiveDimension/Amplitude.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.ProjectiveDimension.HasFiniteProjectiveDimension`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
