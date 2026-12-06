# Germs of nonzero sections and avoidance of the generic point

Module `StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module L on X, an open U, a point x ∈ U, a global section s, and a `Γ(U, 𝒪_X)`-linear equivalence `Γ(U, L) ≃ Γ(U, 𝒪_X)`, `germ_restrict_eq_smul` expresses the germ of `s|_U` as the germ of its coordinate times the germ of the section corresponding to 1. The identity holds on sections by linearity and then passes to germs.

If X is integral and L invertible, `germ_ne_zero_of_ne_zero` gives nonzero germs everywhere for nonzero s; `germ_frameSections_ne_zero` then gives nonzero germs for the function representing s under a trivialization of L over an open. At the generic point the stalk is a field, so the nonzero local equation generates the unit ideal. Thus `genericPoint_notMem_range_subschemeι_zeroScheme` excludes the generic point from `Z(s)`. `isInvertible_sheafObj_modulePullback` gives invertibility under arbitrary pullback; `pullbackGlobalSections_ne_zero_of_isIso` shows that pulling back a nonzero section of an invertible module on an integral scheme along an isomorphism gives a nonzero section: vanishing would force the isomorphism to factor through the zero scheme, which misses the generic point.

The module docstring announces Tag 02SK, the equality of the divisor of s with the cycle of Z(s) and of c₁(L) ∩ [X] with its class; neither equality, nor the coordinate and order-of-vanishing results it lists, is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ChernCap42/DivisorOfSectionCycle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 7 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
