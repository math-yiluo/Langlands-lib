# Geometric regularity over a directed union of subfields

Module `StacksFrontier.RingTheory.GeometricallyRegular.Colimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.StacksIsGeometricallyRegular.of_directed_of_iSup_eq_top` considers a nonempty directed family `t : ι → Subfield k` with `⨆ i, t i = ⊤`. A `k`-algebra `A` that is geometrically regular over every `t i` (by restriction of scalars) is geometrically regular over `k`.

To test a finite field extension, choose a basis and descend the finitely many multiplication and unit coefficients to one member of the family. Its span over the subfield is a subalgebra with that basis (`Stacks.GeometricallyRegular.FieldColimit.exists_subalgebra_basis_of_repr_mem`), and extending scalars back to `k` recovers the original extension (`Stacks.GeometricallyRegular.FieldColimit.lift_bijective_of_basis`). The proof thereby reduces regularity of the tensor-product test to a test at that subfield.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07QG](https://stacks.math.columbia.edu/tag/07QG) | `StacksIsGeometricallyRegular.of_directed_of_iSup_eq_top` | The source's `k = colim k_i` over subfields is a directed family `t : ι → Subfield k` with `⨆ i, t i = ⊤`, equivalently (`Subfield.mem_iSup_of_directed`) every element of `k` lying in some `t i`; `Nonempty ι` is necessary, since for `ι` empty and `k` a prime field the supremum is `⊤` and the hypothesis vacuous. `A` is a `t i`-algebra by restriction of scalars along `t i ↪ k` (`IsScalarTower ↥(t i) k A`), and geometric regularity is `Algebra.IsGeometricallyRegular` (Definition 0382), which already implies the Noetherianness Definition 0382 assumes. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyRegular/Colimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsGeometricallyRegular.of_directed_of_iSup_eq_top` is `Algebra.StacksIsGeometricallyRegular.of_directed_of_iSup_eq_top` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
