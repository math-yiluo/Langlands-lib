# The equational criterion for a vanishing tensor sum

Module `StacksFrontier.Algebra.Category.Ring.Epi.Cardinality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `M,N` modules and `y : J → N` a generating family. The theorem `equationalCriterion_infinitary` says that if a finitely supported family `m : J →₀ M` satisfies `∑ⱼ mⱼ ⊗ yⱼ = 0`, then there are finitely many `xᵢ ∈ M` and finitely supported families `aᵢ : J →₀ R` such that `mⱼ = ∑ᵢ aᵢⱼ • xᵢ` and `∑ⱼ aᵢⱼ • yⱼ = 0` for every `i`. The ring, modules and index type share one universe.

The generating family gives a surjection from the free module on `J` onto `N`. Right exactness of tensoring shows that the lifted tensor comes from the tensor product of the kernel with `M`; a finite pure-tensor expansion there yields the coefficients. The module docstring also describes the tensor-product characterization of ring epimorphisms (`epi_iff_tmul`), the criterion `tmul_one_eq_one_tmul_iff` and the cardinality bound `epi_card_le`; none of them is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/Ring/Epi/Cardinality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 1 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 6 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
