# Extending derivations to localizations and completions

Module `StacksFrontier.RingTheory.Derivation.Extension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Derivations here are taken over ℤ. `ExtendsAlong φ D D'` says that a derivation D' of R' extends a derivation D of R along φ : R → R', that is, D'(φ r) = φ(D r) for all r.

For a localization L of R at a submonoid S, `locDeriv D S L` is a derivation of L, and `locDeriv_extendsAlong` says that it extends D. To construct it, encode D by the ring map r ↦ (r, D r) from R to the dual numbers over L (`locDualHom`). Its values on S are units, so it lifts to L (`locDualLift`); the second coordinate gives the extended derivation.

`exists_derivation_adicCompletion` says that D extends to a derivation of the I-adic completion of R, for any ideal I. By the product rule D sends Iⁿ⁺¹ into Iⁿ (`map_mem_pow_of_mem_pow_succ`); the induced maps R/Iⁿ⁺¹ → R/Iⁿ (`derivMod`) commute with the transition maps, and applied componentwise they give the derivation.

The module docstring also announces uniqueness of the extension to a localization and an extension of a multiple gᴺD to a finite type R-algebra, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07PE](https://stacks.math.columbia.edu/tag/07PE) | `locDeriv` | (2): the extension itself |
| [07PE](https://stacks.math.columbia.edu/tag/07PE) | `locDeriv_extendsAlong` | (2): the extension property of `locDeriv` |
| [07PE](https://stacks.math.columbia.edu/tag/07PE) | `exists_derivation_adicCompletion` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Derivation/Extension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 19 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.DerivationExtension.clearDenomDeriv`, `Stacks.DerivationExtension.clearDenomDeriv_algebraMap_algebraMap`, `Stacks.DerivationExtension.clearDenomDeriv_apply`, `Stacks.DerivationExtension.derivation_ext_of_algebraMap`, `Stacks.DerivationExtension.exists_derivation_clear_denominators`, `Stacks.DerivationExtension.exists_pow_smul_mem_range`, `Stacks.DerivationExtension.locDeriv_unique`, `Stacks.DerivationExtension.map_locDeriv_eq_zero`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
