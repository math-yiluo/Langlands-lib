# Existence of K-injective resolutions

Module `StacksFrontier.Algebra.Homology.DerivedCategory.ExistsKInjectiveResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Grothendieck abelian category A, `Stacks.Cohomology.moduleExistsKInjectiveResolution` gives, for every integer-indexed cochain complex K, a quasi-isomorphism K → I with I K-injective. It takes I and the arrow from the value at K of the functorial K-injective resolution and its natural inclusion. The conclusion records existence, not a new functorial construction. Despite its name, the result is not restricted to categories of modules.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/ExistsKInjectiveResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
