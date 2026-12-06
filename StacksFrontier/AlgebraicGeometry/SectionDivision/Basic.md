# Dividing a section by a nonvanishing section of an invertible module

Module `StacksFrontier.AlgebraicGeometry.SectionDivision.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed space with local stalks and `L` an invertible sheaf of modules (`IsInvertible`). On an open `V` contained in the nonvanishing locus `nonvanishingOpen L s` of a global section `s`, multiplication by `s|_V` is a bijection from `𝒪_X(V)` to `L(V)`. `divBySection L s hV t` is its inverse applied to `t`: the unique `t/s` with `(t/s) · s|_V = t` (`smul_divBySection`, `divBySection_eq_of_smul_eq`).

- `divBySection_self`: `s/s = 1`.
- `divBySection_trans`: where `s` and `t` are both nonvanishing, `u/s = (u/t)(t/s)`.
- `divBySection_mul_divBySection`, `isUnit_divBySection`: there `t/s` is a unit with inverse `s/t`.
- `map_divBySection`: restriction to a smaller open commutes with division; `secRestr_sections_eval` is the restriction of a global section used for it.

Each identity is proved by the uniqueness of the quotient applied to an explicit witness.

The module docstring also announces linearity of the quotient in the numerator, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionDivision/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.divBySection_add`, `Stacks.SheafOfModules.divBySection_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
