# Maps of ideal-power quotients and their annihilators

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.AdicQuotientMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal-sheaf data I and J, an inequality Jⁿ ≤ Iᵐ yields containment of JⁿM in IᵐM. Under a map f : M → N it yields containment in the inverse image of IᵐN, by linearity on affine sections. The constructions `submoduleMapOfComap` and `quotientMapOfComap` provide the induced submodule and quotient maps under such containment. Thus `idealPowerQuotientMap` gives M/JⁿM → N/IᵐN commuting with the quotient projections, and `idealPowerQuotientDrop` specializes it to the transition map for a single ideal when the exponent decreases.

For quasi-coherent M, the quotient M/IⁿM is quasi-coherent. The lemma `pow_smul_top_idealPowerQuotient_eq_bot` shows that I(U)ⁿ annihilates its sections on each affine U: sections of the quotient lift and the projection kills the multiples. The affine universal property gives `idealPowerMultiple_idealPowerQuotient_eq_bot` for the whole sheaf. The functoriality of these maps in the module (identities, composites, epimorphisms, isomorphisms), the coherence of the quotient and the criteria for the quotient map to be an isomorphism, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/AdicQuotientMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 18 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
