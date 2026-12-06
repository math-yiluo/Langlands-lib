# Flat modules in short exact sequences

Module `StacksFrontier.RingTheory.Flat.ShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 0 → M′ → M → M″ → 0 be a short exact sequence over a commutative ring R. `flat_of_flat_of_flat` proves M flat if M′ and M″ are flat; `flat_of_flat_of_flat_quotient` proves M′ flat if M and M″ are flat. The proofs test whether tensoring an injection remains injective and use the naturality square to compare its kernels across the three modules.

`flat_tor_zero` proves that tensoring a short exact sequence with flat quotient by any R-module preserves short exactness. The quotient's flatness ensures injectivity on the left, and right exactness of tensor supplies the other two conditions.

For ideals p of R and I of an R-algebra A with A/I flat over R, `Ideal.map_inf_le_map_mul_of_flat` proves pA ∩ I ⊆ (pA)I. It uses the equational criterion for flatness to write a relation in A/I as a trivial relation, and then lifts the corrections into I. The module docstring is about the formula IM ∩ JM = (I ∩ J)M for a flat module M (Tag 0BBY), which is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00HM](https://stacks.math.columbia.edu/tag/00HM) | `flat_of_flat_of_flat` |  |
| [00HM](https://stacks.math.columbia.edu/tag/00HM) | `flat_of_flat_of_flat_quotient` |  |
| [00HL](https://stacks.math.columbia.edu/tag/00HL) | `flat_tor_zero` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.4.3 | `flat_of_flat_of_flat` | M is flat |
| EGA | 0 6.1.2 | `flat_of_flat_of_flat` | M' flat implies M flat |
| EGA | III 6.5.10 | `flat_of_flat_of_flat` | special case |
| EGA | IV 2.1.8 | `flat_of_flat_of_flat` | (ii) |
| SGA | 1 IV 1.1 | `flat_of_flat_of_flat` | (ii) |
| EGA | 0 20.6.21 | `flat_of_flat_of_flat_quotient` | more general |
| EGA | 0 6.1.2 | `flat_of_flat_of_flat_quotient` | M flat implies M' flat |
| EGA | IV 2.1.10 | `flat_of_flat_of_flat_quotient` | Affine case |
| EGA | IV 2.1.8 | `flat_of_flat_of_flat_quotient` | (ii) |
| SGA | 1 IV 1.1 | `flat_of_flat_of_flat_quotient` | (ii) |
| SGA | 4 XVII 4.1.1 | `flat_of_flat_of_flat_quotient` | (i), special case |
| SGA | 6 I 5.1.1 | `flat_of_flat_of_flat_quotient` | special case |
| EGA | IV 2.1.8 | `flat_tor_zero` | (i), affine case |
| EGA | 0 15.1.17 | `flat_tor_zero` | more general |
| EGA | 0 6.1.2 | `flat_tor_zero` |  |
| SGA | 1 IV 1.1 | `flat_tor_zero` |  |
| SGA | 3 XV 2.10 | `flat_tor_zero` | partial |
| SGA | 4 XVII 4.1.1 | `flat_tor_zero` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 5 are kept. The 5 left out are not needed by the results for which the extract is made: `ideal_smul_top_inf`, `ideal_smul_top_inf_le`, `phiMap`, `phiMap_rTensor_inclusion`, `tensor_inf_exact`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 18 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
