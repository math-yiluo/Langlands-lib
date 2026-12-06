# Triviality of twists on projective zero-space

Module `StacksFrontier.AlgebraicGeometry.Variety.EulerChar.HilbertPolynomialNumerical`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `AlgebraicGeometry.isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top`: on a ringed space whose stalk rings are local, if a global section s of an invertible module L has nonvanishing locus the whole space, multiplication by s is an isomorphism 𝒪 ⟶ L. Every component of the morphism is bijective because every open lies in the nonvanishing locus.
- `AlgebraicGeometry.unitModuleIsoTwistingSheafOneOneVariable`: for a commutative ring A, 𝒪 ≅ 𝒪(1) on `Proj A[T₀]`, a polynomial ring in one variable. The section T₀/1 of 𝒪(1) does not vanish on D₊(T₀), which is the whole of Proj.
- `AlgebraicGeometry.twistingSheafIsoUnitModuleOneVariable`: 𝒪(d) ≅ 𝒪 on `Proj A[T₀]` for every d ∈ ℤ, from 𝒪(1)^{⊗d} ≅ 𝒪(d) and the degree-one case.
- `AlgebraicGeometry.projectiveTwistingSheafZeroIsoUnit`: for any scheme S and d ∈ ℤ, the pullback of the twisting sheaf 𝒪(d) of the integral model `Proj ℤ[T₀]` along ℙ⁰_S ⟶ ℙ⁰_ℤ is isomorphic to the structure sheaf of ℙ⁰_S.

The module docstring announces the triviality of all twists of modules on ℙ⁰ and the theorem that the Hilbert polynomial of a coherent sheaf on projective space is numerical, with its difference formulas; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.5.2 | `isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/EulerChar/HilbertPolynomialNumerical.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 4 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hilbertPolynomial_eq_eulerCharacteristic`, `AlgebraicGeometry.hilbertPolynomial_sub_eq_eulerCharacteristic_of_shortExact`, `AlgebraicGeometry.hilbertPolynomial_sub_eq_eulerCharacteristic_of_shortExact'`, `AlgebraicGeometry.hilbertPolynomial_sub_eq_of_euler_add`, `AlgebraicGeometry.isNumericalPolynomial_hilbertPolynomial`, `AlgebraicGeometry.projectiveTwistZeroIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
