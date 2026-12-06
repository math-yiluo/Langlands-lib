# Descent and finite models of modules

Module `StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Faithfully flat descent

`Module.FinitePresentation.of_isBaseChange_of_faithfullyFlat` descends finite presentation from a faithfully flat R-algebra S. The S-module may be any model of the base change, specified by `IsBaseChange`. Faithfully flat descent first gives a finite generating set over R. For a finite free presentation surjection, flatness identifies the base change of its kernel with the kernel of the base-changed surjection; finite presentation over S makes the latter finitely generated, and faithful flatness reflects finite generation.

`Module.CountablyGenerated` means a generating set that is finite or countably infinite. It is equivalent to being a quotient of a free module on an at most countable set, and is preserved by surjections and linear equivalences. The theorem `countablyGenerated_of_faithfullyFlat_baseChange` descends this property from S ⊗ᵣ M to M. Take the union of the finitely many M-coordinates in a pure-tensor expression for each of the countably many generators over S. Their R-span maps surjectively to M after base change and hence already over R.

## Finite models through a localization and quotient

`Module.exists_finite_isBaseChange_of_surjective_algebraMap` assumes a localization Rₛ of R and a surjective R-algebra map Rₛ ⟶ R′. Any finite R′-module M′ is the base change of a finite R-module M; the same M is finitely presented if M′ is. This statement uses a localization and surjection, not a faithful-flatness hypothesis. The proof lifts generators from a finite free module over R. In the finitely presented case it clears denominators in a finite set of relations over R′ and takes the quotient by the resulting finite relations over R.

The two directions of Tag 00QQ for algebras are Mathlib's `Algebra.FinitePresentation.baseChange` and `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat`, as a comment in the file records. The module docstring also lists results on projectivity, Noetherian and reduced descent, finite type and localized finite models; these are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03C4](https://stacks.math.columbia.edu/tag/03C4) | `FinitePresentation.of_isBaseChange_of_faithfullyFlat` | Part (2). Part (1) is `Module.Finite.of_finite_tensorProduct_of_faithfullyFlat` and part (3) is `Module.Flat.of_flat_tensorProduct`, both in Mathlib. |
| [0GVD](https://stacks.math.columbia.edu/tag/0GVD) | `countablyGenerated_of_faithfullyFlat_baseChange` |  |
| [05N5](https://stacks.math.columbia.edu/tag/05N5) | `exists_finite_isBaseChange_of_surjective_algebraMap` | Stated for an arbitrary surjection `Rₛ → R'` from a localization `Rₛ = S⁻¹R` in place of `R' = S⁻¹(R/I)`, of which it is the case `R' = Rₛ ⧸ I·Rₛ`; `S⁻¹(M/IM)` is the base change `R' ⊗_R M`, pinned by `IsBaseChange R' g` for the source's map `g : M → M'`. Items (1) and (2) are the two conjuncts. |
| [00QQ](https://stacks.math.columbia.edu/tag/00QQ) | `Algebra.FinitePresentation.baseChange` | a base change of an algebra of finite presentation is of finite presentation |
| [00QQ](https://stacks.math.columbia.edu/tag/00QQ) | `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat` | finite presentation descends along a faithfully flat base change |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.5.3 | `fg_ker_of_faithfullyFlat` | special case |
| EGA | IV 2.5.2 | `FinitePresentation.of_isBaseChange_of_faithfullyFlat` | (ii), descent, affine |
| EGA | IV 2.5.3 | `FinitePresentation.of_isBaseChange_of_faithfullyFlat` | fin. pres., descent |
| SGA | 1 VIII 1.11 | `FinitePresentation.of_isBaseChange_of_faithfullyFlat` | fin. pres., descent |
| SGA | 1 VIII 1.10 | `FinitePresentation.of_isBaseChange_of_faithfullyFlat` | fin. pres., affine |
| SGA | 4½ Arcata 1.4.2 | `FinitePresentation.of_isBaseChange_of_faithfullyFlat` | (ii), fin. presentation |
| SGA | 1 VIII 3.6 | `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat` | affine case |
| SGA | 3 VIB 10.8 | `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat` | special case |
| SGA | 3 XIX 2.1 | `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat` | special case |
| SGA | 6 VIII 1.6 | `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat` | special case |
| EGA | IV 2.7.1 | `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat` | special case |
| EGA | IV 2.7.1.1 | `Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/FaithfullyFlat/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 15 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 12 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 10 others belong to declarations left out.
