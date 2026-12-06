# Pullback of a linear system and its projective morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPullbackFamily`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `FamilyDivisors` over a field k and `g : Y → X`, `Stacks.Bertini.FamilyDivisors.pullbackAlong` keeps the vector space and basis and uses `g^*L` on Y, with the linear map to sections given by pullback. The field and vector-space identities are `pullbackAlong_k` and `pullbackAlong_V`. A family of vectors yielding stalk generators before pullback still generates after pullback (`generatesBy_pullbackAlong`).

For a generating basis indexed by `Fin (n + 1)`, the new projective-space morphism is g followed by the old one (`toProjectiveSpace_pullbackAlong`), by pullback compatibility of the coordinate construction. If g is an immersion and the original morphism is immersive, their composite is immersive (`isImmersive_pullbackAlong`). The module docstring also announces generation by all of V and the description of the divisors of the restricted system as inverse images; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniPullbackFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.divisor_pullbackAlong`, `Stacks.Bertini.FamilyDivisors.generates_pullbackAlong`, `Stacks.Bertini.FamilyDivisors.isImmersive_pullbackAlong_basis`, `Stacks.Bertini.FamilyDivisors.parameterBase_pullbackAlong`, `Stacks.Bertini.FamilyDivisors.pullbackAlong_sectionOf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
