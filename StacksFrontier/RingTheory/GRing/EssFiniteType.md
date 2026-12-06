# G-rings and essentially finite-type algebras

Module `StacksFrontier.RingTheory.GRing.EssFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `isGRing_of_essFiniteType`: if `R` is a G-ring (`StacksIsGRing`) and `S` is an `R`-algebra essentially of finite type, then `S` is a G-ring.
- `isGRing_basic_examples`: fields are G-rings; a Noetherian local ring precomplete for its maximal ideal is a G-ring; `ℤ` is a G-ring; a Dedekind domain whose fraction field has characteristic zero is a G-ring; and a finite-type algebra over a G-ring is a G-ring.

## Proofs

For `isGRing_of_essFiniteType`, the G-ring property is shown to pass to `R[X]`, then by induction to polynomial rings in finitely many variables, to quotients (by the quasi-finite ascent of the file on criteria for G-rings) and to localizations. For `R[X]`, let `q` be a prime over `p` in `R`. The completion `C` of `R[X]_q` is formally smooth over `R_p` for the extended adic topology (`formallySmoothNAdic_adicCompletion`), so `R_p → C` is regular; a derivation of `C` over `R` sending `X` to `1` then shows that the fibres of `R[X]_q → C` are geometrically regular.

In `isGRing_basic_examples`, fields and precomplete local rings come from the file on criteria for G-rings. For a Dedekind domain, each local ring is a field or a discrete valuation ring with complete discrete valuation ring as completion; the closed fibre is the residue field and the generic fibre is regular over a field of characteristic zero, hence geometrically regular.

The file also has the public lemmas `exists_sub_algebraMap_mem_pow_map` (an element of the `I`-adic completion, `I` finitely generated, agrees with an element of `R` modulo any power of the extended ideal) and `adicCompletion_ringHom_ext_of_pow_le_ker` (two ring maps out of the completion that agree on `R` and kill a power of the extended ideal are equal).

## Watch for

The module docstring also announces `isGeometricallyRegular_formalFiber_polynomial` and `exists_filteredColimit_henselianLocalGRing` (Tags 07PU and 0A41); neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07PV](https://stacks.math.columbia.edu/tag/07PV) | `isGRing_of_essFiniteType` |  |
| [07PX](https://stacks.math.columbia.edu/tag/07PX) | `isGRing_basic_examples` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.8.4 | `isGRing_of_isDedekindDomain_of_charZero` | partial |
| SGA | 3 VIB 10.10 | `isGRing_basic_examples` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GRing/EssFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 67 declarations of the source file 29 are kept. The 38 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
