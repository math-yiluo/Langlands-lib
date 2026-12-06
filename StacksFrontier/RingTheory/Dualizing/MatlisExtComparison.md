# Matlis comparison for Ext into a normalized dualizing complex

Module `StacksFrontier.RingTheory.Dualizing.MatlisExtComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative Noetherian local ring and `ω` a normalized dualizing complex. For an injective hull `E` of the residue field with chosen monomorphism, `exists_naturalMatlisExtComparison` provides additive equivalences `Ext^0_A(N[0],ω) ≃ Hom_A(N,E)` on finite-length modules `N`, natural by precomposition. It takes degree-zero cohomology of the natural comparison of derived Hom with Matlis duality and uses the natural Ext–cohomology comparison.

For finite `M` and `i<0`, `bijective_extComparison_quotientMaximalIdealPowerTorsion` proves that the quotient by maximal-ideal-power torsion induces an isomorphism on `Ext^i_A(-,ω)`. Indeed the torsion submodule has finite length, so its terms in degrees `i-1` and `i` vanish in the long exact sequence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/MatlisExtComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
