# Strictly perfect approximations and restriction to nested opens

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restricting a module sheaf to an open subspace of a ringed space can be read as restriction to its slice site followed by the module-category equivalence. The file provides this comparison, transports null homotopies, and proves exactness of open restriction by showing preservation of finite limits and colimits.

For a strictly perfect complex, the stupid truncation above a lower degree is still strictly perfect. The direct-summand lemmas construct finite free summands from a split kernel, and use the null homotopy of a chain map with two consecutive isomorphism components to obtain such a summand for the preceding cycles.

For an open of an open, `nestedModulesEquivalence` identifies the twice-restricted ringed-space module category with the category on the corresponding ambient open. The equivalence preserves the structure sheaf, finite free summands and strict perfection, and compares the restricted complexes. `exists_strictlyPerfect_approximation_of_nested` transports a supplied strictly perfect complex approximating the twice-restricted complex to an approximation on the corresponding single open. It preserves a specified upper bound on the terms, isomorphisms on cohomology above m and an epimorphism in degree m. It does not construct the initial approximation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 32 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.overFunctor_additive`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
