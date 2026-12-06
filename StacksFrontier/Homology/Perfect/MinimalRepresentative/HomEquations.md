# Descending homotopy equations through localization

Module `StacksFrontier.Homology.Perfect.MinimalRepresentative.HomEquations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_away_homotopy_model`: let S be a submonoid of a commutative ring R (`Small.{v} R`), L a cochain complex of R-modules and X a family of R-modules, all with finitely presented terms vanishing outside a finite set of degrees. If a complex with terms `S⁻¹X i` and some differential is homotopy equivalent to `S⁻¹L`, then for some s ∈ S there is a complex Q over `R_s` with terms `X i` localized at the powers of s and a homotopy equivalence between Q and the localization of L at s. The proof encodes differential, chain-map and homotopy identities as a finite system of equations between module maps, written as formal expressions (`HomExpression`). Localization of the relevant Hom modules permits common denominators for solutions and a common annihilator for the equation defects. After inverting the resulting element, the descended differential squares to zero and the descended maps and homotopies exhibit the required homotopy equivalence. Finite support is what reduces the equations and denominator choices to finitely many.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/MinimalRepresentative/HomEquations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
