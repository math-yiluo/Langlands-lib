# Strict perfection under further slice restriction

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.InvertibleObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isStrictlyPerfect_of_iso` transports strict perfection across a complex isomorphism. `restrictComplexOverIso` compares restriction first to a slice and then along W → V with restriction directly to W. For an arrow g : W → V, `isDirectSummandOfFiniteFree_over` says that if the restriction of an O-module to V is a direct summand of a finite free module, so is its restriction to W, and `isStrictlyPerfect_restrictComplex` says the same for strict perfectness of the restriction of a complex; both restrict along g, which carries the structure sheaf to the structure sheaf.

`strictlyPerfectSieve` is the sieve of arrows into an object whose source restriction is strictly perfect; further restriction proves downward closure. If this sieve covers every object, `isPerfectComplex_of_strictlyPerfectSieve` obtains perfection by taking each restriction itself as the local model with the identity quasi-isomorphism.

The module docstring announces that a direct sum of shifted invertible modules over a locally finite product decomposition of the structure sheaf is perfect; that result and its definitions are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/InvertibleObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 7 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
