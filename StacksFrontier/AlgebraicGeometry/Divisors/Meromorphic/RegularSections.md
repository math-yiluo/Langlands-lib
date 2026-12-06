# Regularity of sections and regular germs

Module `StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules L over the structure sheaf 𝒪 of a ringed site, under the file's sheafification hypotheses for abelian groups, `StacksIsRegularSection` says that the global section s is regular: the morphism 𝒪 → L, f ↦ f • s, that Mathlib's `SheafOfModules.unitHomEquiv` attaches to s is a monomorphism. It is defined for every sheaf of modules, not only invertible ones.

For an affine open U of a scheme X, `isSMulRegular_germ_of_isAffineOpen` shows that the germ of a nonzerodivisor of 𝒪_X(U) at any x ∈ U is a nonzerodivisor of the stalk, because the stalk is a localization of 𝒪_X(U). The sectionwise, stalkwise and affine-open characterisations of regular sections of the structure sheaf, and the lemmas on nonzerodivisors along ring maps, which the module docstring announces, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WY](https://stacks.math.columbia.edu/tag/01WY) | `StacksIsRegularSection` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/RegularSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 2 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsRegularSection` is `AlgebraicGeometry.StacksIsRegularSection` here.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
