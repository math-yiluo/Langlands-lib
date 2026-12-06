# Finite closed sets of closed points

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CartierAfterPointBlowups`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The private lemma `finite_of_forall_isClosed_singleton` shows that a closed subset of a quasi-sober Noetherian topological space is finite if each of its points is closed. A closed subset has a finite decomposition into closed irreducible subsets. By quasi-sobriety each of those is the closure of a point, which the hypothesis makes a singleton.

The module docstring announces that a closed subscheme of a regular two-dimensional Noetherian scheme becomes an effective Cartier divisor after finitely many blowups at closed points, with its supporting lemmas; none of these results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/EmbeddedResolution/CartierAfterPointBlowups.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
