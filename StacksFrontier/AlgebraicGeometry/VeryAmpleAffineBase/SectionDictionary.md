# Coordinate ratios of pulled-back twisting sections

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.SectionDictionary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded commutative ring A with pieces 𝒜 n and `α : X ⟶ Proj A`, `pullbackTwistOne` is α^*𝒪(1); `coordSection` is the global section of it pulled back from the degree-one section of y ∈ 𝒜 1, `coordSectionOn` the degree-one section of p restricted to D₊(q), `awayCoord` the fraction p/q of A₍q₎ for p, q ∈ 𝒜 1, and `pullbackAwayCoord` its pullback α^♯(p/q) to an open W inside α⁻¹(D₊(q)). `coordSectionOn_eq_smul`: on D₊(q) the section of p is p/q times the section of q. Pulling this back (`resM_coordSection`) gives `resM_coordSection_eq_smul`: (α^*p)|_W = α^♯(p/q)·(α^*q)|_W.

For an isomorphism e : α^*𝒪(1) ≅ L with L invertible, let s_i be the image under e of the section of y_i ∈ 𝒜 1. `resO_ratio_eq_pullbackAwayCoord` identifies the ratio s_k/s_i on W with α^♯(y_k/y_i), assuming W lies in α⁻¹(D₊(y_i)) and in the nonvanishing open of s_i. Restriction commutes with e (`resM_app`), and cancelling the nonvanishing section s_i identifies the two functions.

The module docstring also lists the identity α^♯(y_i/y_i) = 1 among the main results; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/SectionDictionary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.CoordinateDictionary.pullbackAwayCoord_self`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
