# Universal exactness and flatness of the outer terms

Module `StacksFrontier.RingTheory.Flat.UniversallyExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R : Type u`, the structure `UniversallyExact u v` for maps `u : M₁ →ₗ[R] M₂` and `v : M₂ →ₗ[R] M₃` (modules in `Type u`) says that `u` is injective, `v` is surjective, `Function.Exact u v` holds, and `u` is `UniversallyInjective`: `u ⊗ id_Q` is injective for every `R`-module `Q` in `Type u`. Its fields are `UniversallyExact.injective_u`, `UniversallyExact.surjective_v`, `UniversallyExact.exact` and `UniversallyExact.universally_injective_u`.

`UniversallyExact.flat_of_middle_flat`: if `M₂` is flat, then `M₁` and `M₃` are flat. For `M₁`, tensoring an injection `g` with `M₁` and then with `u` equals tensoring with `M₂` after `u`, which is injective. For `M₃`, a diagram chase in the tensored rows, using the cokernel of `g` and universal injectivity of `u`, shows that `M₃ ⊗ g` has zero kernel.

The module docstring also announces that split sequences and directed colimits of universally exact sequences are universally exact; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [058I](https://stacks.math.columbia.edu/tag/058I) | `UniversallyExact` | universally exact |
| [058P](https://stacks.math.columbia.edu/tag/058P) | `UniversallyExact.flat_of_middle_flat` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.7.4 | `UniversallyExact.flat_of_middle_flat` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/UniversallyExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 46 declarations of the source file 8 are kept. The 38 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
