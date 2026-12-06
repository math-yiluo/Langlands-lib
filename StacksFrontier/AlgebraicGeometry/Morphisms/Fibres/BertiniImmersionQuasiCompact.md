# Noetherianity from an immersive linear system

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniImmersionQuasiCompact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A basis indexed by `Fin (m + 1)` makes the linear system V nontrivial (`Stacks.Bertini.FamilyDivisors.nontrivial_of_basis`). Then the underlying space of `𝐏(V)` is Noetherian, by properness and local finite type over the field (`noetherianSpace_projectiveSpaceOfModule`). When a generating basis gives an immersion `X → 𝐏(V)`, X has Noetherian underlying space by the induced topology (`noetherianSpace_of_isImmersive`).

For smooth X over an algebraically closed field and a generating linear system with such an immersive basis, `forGeneral_smooth_specializedDivisor_of_generates_pointwise_of_basis'` gives smoothness of the specialized divisor for general parameters, meaning on a single nonempty open of the parameter space over all field extensions. Noetherianity supplies, through an instance, the quasi-compactness needed by the version with that extra hypothesis. The lemma stating quasi-compactness of X itself, which the docstrings name, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniImmersionQuasiCompact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.quasiCompact_of_isImmersive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
