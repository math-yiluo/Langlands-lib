# Regular rings ascend along smooth algebra maps

Module `StacksFrontier.RingTheory.Smooth.RegularRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.stacks_isRegularRing_of_smooth` (Stacks 07NF): if `S` is a smooth `R`-algebra (`Algebra.Smooth R S`) and `R` is a regular ring, then `S` is a regular ring. Regularity is Mathlib's `IsRegularRing`, which includes Noetherianness. The theorem is a restatement of `Stacks.Smooth.RegularRingAscent.solution`.

Further results of the namespace `Stacks.Smooth.RegularRingAscent`:

- `hasPropertyRk_of_isRegularRing` and `isRegularRing_of_forall_hasPropertyRk`: a ring is regular exactly when it is Noetherian and has Serre's property `(R_k)` for every `k`.
- `isRegularRing_of_formallySmooth`: a finite type, formally smooth algebra over a field is a regular ring, by the regularity clause of Lemma 00TT at each prime.
- `isRegularRing_fibreRing`: for `S` of finite type and formally smooth over `R`, every fibre ring `S ⊗_R κ(𝔭)` is regular.

The main proof: `S` is Noetherian, being of finite type over `R`; the fibre rings are regular and `R` is regular, so `(R_k)` ascends to `S` for every `k` by Lemma 033A (`property_Rk_of_flat_of_fibre_of_base`), and `S` is regular.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07NF](https://stacks.math.columbia.edu/tag/07NF) | `Algebra.stacks_isRegularRing_of_smooth` | The ring map is an `Algebra R S` instance and smoothness of it is Mathlib's `Algebra.Smooth R S` (equivalently `(algebraMap R S).Smooth`, by `RingHom.smooth_algebraMap`), as in the companion statements 033B and 033C; regularity is Mathlib's `IsRegularRing`, Definition 00OD verbatim, which already contains Noetherianness, so the source's standing convention that a regular ring is Noetherian is carried by the predicate on both sides. Mathlib has the polynomial case and transport along ring equivalences, but no ascent along a smooth map. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 II 3.1 | `Algebra.stacks_isRegularRing_of_smooth` | regular, O_y ⇒ O_x |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/RegularRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.isRegularRing_of_smooth` is `Algebra.stacks_isRegularRing_of_smooth` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
