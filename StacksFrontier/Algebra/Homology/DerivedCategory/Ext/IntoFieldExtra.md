# Maps to an injective stalk over a field

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Ext.IntoFieldExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, any chosen derived category of k-modules, an arbitrary X and an injective coefficient module I, `DerivedCategory.homologyMapToInjectiveEquivAnyModel` gives an additive equivalence from Extⁱ(X,I[0]) to Hom(H⁻ⁱ(X),I). It sends a shifted map to its induced map in cohomology. In any abelian category with a chosen derived category, `map_eq_zero_of_isGE_of_injective_single_anyModel` gives vanishing of maps from X bounded below in degree b to an injective stalk in degree a < b.

Truncating X at −i preserves H⁻ⁱ; vanishing of maps from the upper part and its inverse shift gives injectivity and surjectivity by the Hom exact sequences of the truncation triangle. `homologyMapToInjectiveEquivAnyModel_naturality` proves compatibility with precomposition in X. No boundedness of X is required. The compatibility with postcomposition mentioned in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Ext/IntoFieldExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `DerivedCategory.homologyMapToInjectiveEquivAnyModel_postcomp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
